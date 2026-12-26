import OMAReductions.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230121.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 610 (cases in [461, 610]). -/

namespace OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_461 (hm : 461 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 461)) (h9 : 461 % 11 ≠ 9) (h10 : 461 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 461 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_462 (hm : 462 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 462)) (h9 : 462 % 11 ≠ 9) (h10 : 462 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 462 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_463 (hm : 463 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 463)) (h9 : 463 % 11 ≠ 9) (h10 : 463 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 463 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_464 (hm : 464 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 464)) (h9 : 464 % 11 ≠ 9) (h10 : 464 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 464 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_465 (hm : 465 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 465)) (h9 : 465 % 11 ≠ 9) (h10 : 465 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 465 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (3 ^ 2 + 5 * 3 + 7) ∣ 465 by norm_num) (hd 3 (by norm_num))
private theorem exists_466 (hm : 466 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 466)) (h9 : 466 % 11 ≠ 9) (h10 : 466 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 466 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_467 (hm : 467 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 467)) (h9 : 467 % 11 ≠ 9) (h10 : 467 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 467 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_468 (hm : 468 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 468)) (h9 : 468 % 11 ≠ 9) (h10 : 468 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 468 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_469 (hm : 469 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 469)) (h9 : 469 % 11 ≠ 9) (h10 : 469 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 469 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_470 (hm : 470 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 470)) (h9 : 470 % 11 ≠ 9) (h10 : 470 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 470 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_471 (hm : 471 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 471)) (h9 : 471 % 11 ≠ 9) (h10 : 471 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 471 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_472 (hm : 472 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 472)) (h9 : 472 % 11 ≠ 9) (h10 : 472 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 472 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_473 (hm : 473 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 473)) (h9 : 473 % 11 ≠ 9) (h10 : 473 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 473 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_474 (hm : 474 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 474)) (h9 : 474 % 11 ≠ 9) (h10 : 474 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 474 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_475 (hm : 475 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 475)) (h9 : 475 % 11 ≠ 9) (h10 : 475 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 475 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨2, 99, 374, 387, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_476 (hm : 476 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 476)) (h9 : 476 % 11 ≠ 9) (h10 : 476 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 476 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_477 (hm : 477 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 477)) (h9 : 477 % 11 ≠ 9) (h10 : 477 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 477 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_478 (hm : 478 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 478)) (h9 : 478 % 11 ≠ 9) (h10 : 478 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 478 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_479 (hm : 479 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 479)) (h9 : 479 % 11 ≠ 9) (h10 : 479 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 479 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_480 (hm : 480 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 480)) (h9 : 480 % 11 ≠ 9) (h10 : 480 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 480 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_481 (hm : 481 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 481)) (h9 : 481 % 11 ≠ 9) (h10 : 481 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 481 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_482 (hm : 482 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 482)) (h9 : 482 % 11 ≠ 9) (h10 : 482 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 482 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_483 (hm : 483 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 483)) (h9 : 483 % 11 ≠ 9) (h10 : 483 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 483 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_484 (hm : 484 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 484)) (h9 : 484 % 11 ≠ 9) (h10 : 484 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 484 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_485 (hm : 485 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 485)) (h9 : 485 % 11 ≠ 9) (h10 : 485 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 485 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 64, 416, 421, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_486 (hm : 486 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 486)) (h9 : 486 % 11 ≠ 9) (h10 : 486 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 486 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_487 (hm : 487 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 487)) (h9 : 487 % 11 ≠ 9) (h10 : 487 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 487 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_488 (hm : 488 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 488)) (h9 : 488 % 11 ≠ 9) (h10 : 488 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 488 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_489 (hm : 489 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 489)) (h9 : 489 % 11 ≠ 9) (h10 : 489 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 489 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_490 (hm : 490 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 490)) (h9 : 490 % 11 ≠ 9) (h10 : 490 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 490 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_491 (hm : 491 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 491)) (h9 : 491 % 11 ≠ 9) (h10 : 491 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 491 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_492 (hm : 492 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 492)) (h9 : 492 % 11 ≠ 9) (h10 : 492 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 492 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_493 (hm : 493 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 493)) (h9 : 493 % 11 ≠ 9) (h10 : 493 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 493 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_494 (hm : 494 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 494)) (h9 : 494 % 11 ≠ 9) (h10 : 494 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 494 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_495 (hm : 495 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 495)) (h9 : 495 % 11 ≠ 9) (h10 : 495 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 495 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 94, 400, 411, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_496 (hm : 496 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 496)) (h9 : 496 % 11 ≠ 9) (h10 : 496 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 496 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_497 (hm : 497 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 497)) (h9 : 497 % 11 ≠ 9) (h10 : 497 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 497 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_498 (hm : 498 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 498)) (h9 : 498 % 11 ≠ 9) (h10 : 498 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 498 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_499 (hm : 499 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 499)) (h9 : 499 % 11 ≠ 9) (h10 : 499 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 499 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_500 (hm : 500 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 500)) (h9 : 500 % 11 ≠ 9) (h10 : 500 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 500 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_501 (hm : 501 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 501)) (h9 : 501 % 11 ≠ 9) (h10 : 501 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 501 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_502 (hm : 502 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 502)) (h9 : 502 % 11 ≠ 9) (h10 : 502 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 502 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_503 (hm : 503 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 503)) (h9 : 503 % 11 ≠ 9) (h10 : 503 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 503 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_504 (hm : 504 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 504)) (h9 : 504 % 11 ≠ 9) (h10 : 504 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 504 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_505 (hm : 505 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 505)) (h9 : 505 % 11 ≠ 9) (h10 : 505 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 505 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  by exact absurd (by decide) h10
private theorem exists_506 (hm : 506 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 506)) (h9 : 506 % 11 ≠ 9) (h10 : 506 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 506 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_507 (hm : 507 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 507)) (h9 : 507 % 11 ≠ 9) (h10 : 507 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 507 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_508 (hm : 508 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 508)) (h9 : 508 % 11 ≠ 9) (h10 : 508 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 508 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_509 (hm : 509 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 509)) (h9 : 509 % 11 ≠ 9) (h10 : 509 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 509 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_510 (hm : 510 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 510)) (h9 : 510 % 11 ≠ 9) (h10 : 510 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 510 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_511 (hm : 511 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 511)) (h9 : 511 % 11 ≠ 9) (h10 : 511 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 511 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_512 (hm : 512 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 512)) (h9 : 512 % 11 ≠ 9) (h10 : 512 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 512 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_513 (hm : 513 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 513)) (h9 : 513 % 11 ≠ 9) (h10 : 513 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 513 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_514 (hm : 514 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 514)) (h9 : 514 % 11 ≠ 9) (h10 : 514 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 514 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_515 (hm : 515 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 515)) (h9 : 515 % 11 ≠ 9) (h10 : 515 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 515 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  by exact absurd (by decide) h9
private theorem exists_516 (hm : 516 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 516)) (h9 : 516 % 11 ≠ 9) (h10 : 516 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 516 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_517 (hm : 517 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 517)) (h9 : 517 % 11 ≠ 9) (h10 : 517 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 517 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_518 (hm : 518 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 518)) (h9 : 518 % 11 ≠ 9) (h10 : 518 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 518 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_519 (hm : 519 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 519)) (h9 : 519 % 11 ≠ 9) (h10 : 519 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 519 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_520 (hm : 520 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 520)) (h9 : 520 % 11 ≠ 9) (h10 : 520 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 520 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_521 (hm : 521 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 521)) (h9 : 521 % 11 ≠ 9) (h10 : 521 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 521 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_522 (hm : 522 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 522)) (h9 : 522 % 11 ≠ 9) (h10 : 522 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 522 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_523 (hm : 523 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 523)) (h9 : 523 % 11 ≠ 9) (h10 : 523 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 523 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_524 (hm : 524 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 524)) (h9 : 524 % 11 ≠ 9) (h10 : 524 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 524 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_525 (hm : 525 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 525)) (h9 : 525 % 11 ≠ 9) (h10 : 525 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 525 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (2 ^ 2 + 5 * 2 + 7) ∣ 525 by norm_num) (hd 2 (by norm_num))
private theorem exists_526 (hm : 526 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 526)) (h9 : 526 % 11 ≠ 9) (h10 : 526 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 526 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_527 (hm : 527 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 527)) (h9 : 527 % 11 ≠ 9) (h10 : 527 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 527 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_528 (hm : 528 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 528)) (h9 : 528 % 11 ≠ 9) (h10 : 528 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 528 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_529 (hm : 529 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 529)) (h9 : 529 % 11 ≠ 9) (h10 : 529 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 529 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_530 (hm : 530 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 530)) (h9 : 530 % 11 ≠ 9) (h10 : 530 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 530 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_531 (hm : 531 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 531)) (h9 : 531 % 11 ≠ 9) (h10 : 531 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 531 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_532 (hm : 532 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 532)) (h9 : 532 % 11 ≠ 9) (h10 : 532 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 532 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_533 (hm : 533 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 533)) (h9 : 533 % 11 ≠ 9) (h10 : 533 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 533 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_534 (hm : 534 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 534)) (h9 : 534 % 11 ≠ 9) (h10 : 534 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 534 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_535 (hm : 535 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 535)) (h9 : 535 % 11 ≠ 9) (h10 : 535 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 535 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 31, 501, 502, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_536 (hm : 536 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 536)) (h9 : 536 % 11 ≠ 9) (h10 : 536 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 536 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_537 (hm : 537 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 537)) (h9 : 537 % 11 ≠ 9) (h10 : 537 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 537 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_538 (hm : 538 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 538)) (h9 : 538 % 11 ≠ 9) (h10 : 538 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 538 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_539 (hm : 539 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 539)) (h9 : 539 % 11 ≠ 9) (h10 : 539 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 539 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_540 (hm : 540 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 540)) (h9 : 540 % 11 ≠ 9) (h10 : 540 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 540 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_541 (hm : 541 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 541)) (h9 : 541 % 11 ≠ 9) (h10 : 541 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 541 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_542 (hm : 542 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 542)) (h9 : 542 % 11 ≠ 9) (h10 : 542 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 542 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_543 (hm : 543 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 543)) (h9 : 543 % 11 ≠ 9) (h10 : 543 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 543 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_544 (hm : 544 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 544)) (h9 : 544 % 11 ≠ 9) (h10 : 544 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 544 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_545 (hm : 545 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 545)) (h9 : 545 % 11 ≠ 9) (h10 : 545 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 545 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨6, 189, 350, 398, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_546 (hm : 546 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 546)) (h9 : 546 % 11 ≠ 9) (h10 : 546 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 546 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_547 (hm : 547 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 547)) (h9 : 547 % 11 ≠ 9) (h10 : 547 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 547 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_548 (hm : 548 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 548)) (h9 : 548 % 11 ≠ 9) (h10 : 548 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 548 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_549 (hm : 549 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 549)) (h9 : 549 % 11 ≠ 9) (h10 : 549 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 549 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_550 (hm : 550 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 550)) (h9 : 550 % 11 ≠ 9) (h10 : 550 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 550 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_551 (hm : 551 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 551)) (h9 : 551 % 11 ≠ 9) (h10 : 551 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 551 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_552 (hm : 552 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 552)) (h9 : 552 % 11 ≠ 9) (h10 : 552 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 552 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_553 (hm : 553 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 553)) (h9 : 553 % 11 ≠ 9) (h10 : 553 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 553 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_554 (hm : 554 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 554)) (h9 : 554 % 11 ≠ 9) (h10 : 554 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 554 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_555 (hm : 555 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 555)) (h9 : 555 % 11 ≠ 9) (h10 : 555 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 555 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (8 ^ 2 + 5 * 8 + 7) ∣ 555 by norm_num) (hd 8 (by norm_num))
private theorem exists_556 (hm : 556 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 556)) (h9 : 556 % 11 ≠ 9) (h10 : 556 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 556 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_557 (hm : 557 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 557)) (h9 : 557 % 11 ≠ 9) (h10 : 557 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 557 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_558 (hm : 558 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 558)) (h9 : 558 % 11 ≠ 9) (h10 : 558 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 558 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_559 (hm : 559 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 559)) (h9 : 559 % 11 ≠ 9) (h10 : 559 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 559 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_560 (hm : 560 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 560)) (h9 : 560 % 11 ≠ 9) (h10 : 560 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 560 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_561 (hm : 561 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 561)) (h9 : 561 % 11 ≠ 9) (h10 : 561 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 561 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_562 (hm : 562 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 562)) (h9 : 562 % 11 ≠ 9) (h10 : 562 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 562 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_563 (hm : 563 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 563)) (h9 : 563 % 11 ≠ 9) (h10 : 563 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 563 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_564 (hm : 564 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 564)) (h9 : 564 % 11 ≠ 9) (h10 : 564 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 564 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_565 (hm : 565 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 565)) (h9 : 565 % 11 ≠ 9) (h10 : 565 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 565 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨15, 260, 290, 390, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_566 (hm : 566 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 566)) (h9 : 566 % 11 ≠ 9) (h10 : 566 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 566 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_567 (hm : 567 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 567)) (h9 : 567 % 11 ≠ 9) (h10 : 567 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 567 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_568 (hm : 568 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 568)) (h9 : 568 % 11 ≠ 9) (h10 : 568 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 568 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_569 (hm : 569 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 569)) (h9 : 569 % 11 ≠ 9) (h10 : 569 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 569 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_570 (hm : 570 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 570)) (h9 : 570 % 11 ≠ 9) (h10 : 570 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 570 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_571 (hm : 571 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 571)) (h9 : 571 % 11 ≠ 9) (h10 : 571 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 571 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_572 (hm : 572 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 572)) (h9 : 572 % 11 ≠ 9) (h10 : 572 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 572 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_573 (hm : 573 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 573)) (h9 : 573 % 11 ≠ 9) (h10 : 573 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 573 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_574 (hm : 574 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 574)) (h9 : 574 % 11 ≠ 9) (h10 : 574 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 574 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_575 (hm : 575 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 575)) (h9 : 575 % 11 ≠ 9) (h10 : 575 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 575 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨9, 105, 461, 473, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_576 (hm : 576 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 576)) (h9 : 576 % 11 ≠ 9) (h10 : 576 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 576 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_577 (hm : 577 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 577)) (h9 : 577 % 11 ≠ 9) (h10 : 577 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 577 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_578 (hm : 578 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 578)) (h9 : 578 % 11 ≠ 9) (h10 : 578 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 578 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_579 (hm : 579 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 579)) (h9 : 579 % 11 ≠ 9) (h10 : 579 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 579 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_580 (hm : 580 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 580)) (h9 : 580 % 11 ≠ 9) (h10 : 580 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 580 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_581 (hm : 581 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 581)) (h9 : 581 % 11 ≠ 9) (h10 : 581 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 581 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_582 (hm : 582 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 582)) (h9 : 582 % 11 ≠ 9) (h10 : 582 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 582 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_583 (hm : 583 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 583)) (h9 : 583 % 11 ≠ 9) (h10 : 583 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 583 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_584 (hm : 584 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 584)) (h9 : 584 % 11 ≠ 9) (h10 : 584 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 584 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_585 (hm : 585 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 585)) (h9 : 585 % 11 ≠ 9) (h10 : 585 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 585 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (1 ^ 2 + 5 * 1 + 7) ∣ 585 by norm_num) (hd 1 (by norm_num))
private theorem exists_586 (hm : 586 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 586)) (h9 : 586 % 11 ≠ 9) (h10 : 586 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 586 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_587 (hm : 587 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 587)) (h9 : 587 % 11 ≠ 9) (h10 : 587 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 587 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_588 (hm : 588 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 588)) (h9 : 588 % 11 ≠ 9) (h10 : 588 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 588 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_589 (hm : 589 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 589)) (h9 : 589 % 11 ≠ 9) (h10 : 589 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 589 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_590 (hm : 590 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 590)) (h9 : 590 % 11 ≠ 9) (h10 : 590 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 590 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_591 (hm : 591 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 591)) (h9 : 591 % 11 ≠ 9) (h10 : 591 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 591 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_592 (hm : 592 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 592)) (h9 : 592 % 11 ≠ 9) (h10 : 592 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 592 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_593 (hm : 593 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 593)) (h9 : 593 % 11 ≠ 9) (h10 : 593 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 593 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_594 (hm : 594 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 594)) (h9 : 594 % 11 ≠ 9) (h10 : 594 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 594 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_595 (hm : 595 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 595)) (h9 : 595 % 11 ≠ 9) (h10 : 595 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 595 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 33, 561, 562, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_596 (hm : 596 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 596)) (h9 : 596 % 11 ≠ 9) (h10 : 596 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 596 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_597 (hm : 597 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 597)) (h9 : 597 % 11 ≠ 9) (h10 : 597 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 597 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_598 (hm : 598 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 598)) (h9 : 598 % 11 ≠ 9) (h10 : 598 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 598 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_599 (hm : 599 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 599)) (h9 : 599 % 11 ≠ 9) (h10 : 599 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 599 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_600 (hm : 600 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 600)) (h9 : 600 % 11 ≠ 9) (h10 : 600 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 600 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_601 (hm : 601 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 601)) (h9 : 601 % 11 ≠ 9) (h10 : 601 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 601 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_602 (hm : 602 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 602)) (h9 : 602 % 11 ≠ 9) (h10 : 602 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 602 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_603 (hm : 603 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 603)) (h9 : 603 % 11 ≠ 9) (h10 : 603 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 603 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_604 (hm : 604 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 604)) (h9 : 604 % 11 ≠ 9) (h10 : 604 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 604 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_605 (hm : 605 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 605)) (h9 : 605 % 11 ≠ 9) (h10 : 605 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 605 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 146, 455, 478, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_606 (hm : 606 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 606)) (h9 : 606 % 11 ≠ 9) (h10 : 606 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 606 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_607 (hm : 607 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 607)) (h9 : 607 % 11 ≠ 9) (h10 : 607 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 607 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_608 (hm : 608 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 608)) (h9 : 608 % 11 ≠ 9) (h10 : 608 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 608 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_609 (hm : 609 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 609)) (h9 : 609 % 11 ≠ 9) (h10 : 609 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 609 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_610 (hm : 610 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 610)) (h9 : 610 % 11 ≠ 9) (h10 : 610 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 610 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)

private theorem block_461_485 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 485) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_461 h0 h1 h2 h3
  · exact exists_462 h0 h1 h2 h3
  · exact exists_463 h0 h1 h2 h3
  · exact exists_464 h0 h1 h2 h3
  · exact exists_465 h0 h1 h2 h3
  · exact exists_466 h0 h1 h2 h3
  · exact exists_467 h0 h1 h2 h3
  · exact exists_468 h0 h1 h2 h3
  · exact exists_469 h0 h1 h2 h3
  · exact exists_470 h0 h1 h2 h3
  · exact exists_471 h0 h1 h2 h3
  · exact exists_472 h0 h1 h2 h3
  · exact exists_473 h0 h1 h2 h3
  · exact exists_474 h0 h1 h2 h3
  · exact exists_475 h0 h1 h2 h3
  · exact exists_476 h0 h1 h2 h3
  · exact exists_477 h0 h1 h2 h3
  · exact exists_478 h0 h1 h2 h3
  · exact exists_479 h0 h1 h2 h3
  · exact exists_480 h0 h1 h2 h3
  · exact exists_481 h0 h1 h2 h3
  · exact exists_482 h0 h1 h2 h3
  · exact exists_483 h0 h1 h2 h3
  · exact exists_484 h0 h1 h2 h3
  · exact exists_485 h0 h1 h2 h3
private theorem block_486_510 (n : ℕ) (hlo : 486 ≤ n) (hhi : n ≤ 510) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_486 h0 h1 h2 h3
  · exact exists_487 h0 h1 h2 h3
  · exact exists_488 h0 h1 h2 h3
  · exact exists_489 h0 h1 h2 h3
  · exact exists_490 h0 h1 h2 h3
  · exact exists_491 h0 h1 h2 h3
  · exact exists_492 h0 h1 h2 h3
  · exact exists_493 h0 h1 h2 h3
  · exact exists_494 h0 h1 h2 h3
  · exact exists_495 h0 h1 h2 h3
  · exact exists_496 h0 h1 h2 h3
  · exact exists_497 h0 h1 h2 h3
  · exact exists_498 h0 h1 h2 h3
  · exact exists_499 h0 h1 h2 h3
  · exact exists_500 h0 h1 h2 h3
  · exact exists_501 h0 h1 h2 h3
  · exact exists_502 h0 h1 h2 h3
  · exact exists_503 h0 h1 h2 h3
  · exact exists_504 h0 h1 h2 h3
  · exact exists_505 h0 h1 h2 h3
  · exact exists_506 h0 h1 h2 h3
  · exact exists_507 h0 h1 h2 h3
  · exact exists_508 h0 h1 h2 h3
  · exact exists_509 h0 h1 h2 h3
  · exact exists_510 h0 h1 h2 h3
private theorem block_511_535 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 535) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_511 h0 h1 h2 h3
  · exact exists_512 h0 h1 h2 h3
  · exact exists_513 h0 h1 h2 h3
  · exact exists_514 h0 h1 h2 h3
  · exact exists_515 h0 h1 h2 h3
  · exact exists_516 h0 h1 h2 h3
  · exact exists_517 h0 h1 h2 h3
  · exact exists_518 h0 h1 h2 h3
  · exact exists_519 h0 h1 h2 h3
  · exact exists_520 h0 h1 h2 h3
  · exact exists_521 h0 h1 h2 h3
  · exact exists_522 h0 h1 h2 h3
  · exact exists_523 h0 h1 h2 h3
  · exact exists_524 h0 h1 h2 h3
  · exact exists_525 h0 h1 h2 h3
  · exact exists_526 h0 h1 h2 h3
  · exact exists_527 h0 h1 h2 h3
  · exact exists_528 h0 h1 h2 h3
  · exact exists_529 h0 h1 h2 h3
  · exact exists_530 h0 h1 h2 h3
  · exact exists_531 h0 h1 h2 h3
  · exact exists_532 h0 h1 h2 h3
  · exact exists_533 h0 h1 h2 h3
  · exact exists_534 h0 h1 h2 h3
  · exact exists_535 h0 h1 h2 h3
private theorem block_536_560 (n : ℕ) (hlo : 536 ≤ n) (hhi : n ≤ 560) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_536 h0 h1 h2 h3
  · exact exists_537 h0 h1 h2 h3
  · exact exists_538 h0 h1 h2 h3
  · exact exists_539 h0 h1 h2 h3
  · exact exists_540 h0 h1 h2 h3
  · exact exists_541 h0 h1 h2 h3
  · exact exists_542 h0 h1 h2 h3
  · exact exists_543 h0 h1 h2 h3
  · exact exists_544 h0 h1 h2 h3
  · exact exists_545 h0 h1 h2 h3
  · exact exists_546 h0 h1 h2 h3
  · exact exists_547 h0 h1 h2 h3
  · exact exists_548 h0 h1 h2 h3
  · exact exists_549 h0 h1 h2 h3
  · exact exists_550 h0 h1 h2 h3
  · exact exists_551 h0 h1 h2 h3
  · exact exists_552 h0 h1 h2 h3
  · exact exists_553 h0 h1 h2 h3
  · exact exists_554 h0 h1 h2 h3
  · exact exists_555 h0 h1 h2 h3
  · exact exists_556 h0 h1 h2 h3
  · exact exists_557 h0 h1 h2 h3
  · exact exists_558 h0 h1 h2 h3
  · exact exists_559 h0 h1 h2 h3
  · exact exists_560 h0 h1 h2 h3
private theorem block_561_585 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 585) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_561 h0 h1 h2 h3
  · exact exists_562 h0 h1 h2 h3
  · exact exists_563 h0 h1 h2 h3
  · exact exists_564 h0 h1 h2 h3
  · exact exists_565 h0 h1 h2 h3
  · exact exists_566 h0 h1 h2 h3
  · exact exists_567 h0 h1 h2 h3
  · exact exists_568 h0 h1 h2 h3
  · exact exists_569 h0 h1 h2 h3
  · exact exists_570 h0 h1 h2 h3
  · exact exists_571 h0 h1 h2 h3
  · exact exists_572 h0 h1 h2 h3
  · exact exists_573 h0 h1 h2 h3
  · exact exists_574 h0 h1 h2 h3
  · exact exists_575 h0 h1 h2 h3
  · exact exists_576 h0 h1 h2 h3
  · exact exists_577 h0 h1 h2 h3
  · exact exists_578 h0 h1 h2 h3
  · exact exists_579 h0 h1 h2 h3
  · exact exists_580 h0 h1 h2 h3
  · exact exists_581 h0 h1 h2 h3
  · exact exists_582 h0 h1 h2 h3
  · exact exists_583 h0 h1 h2 h3
  · exact exists_584 h0 h1 h2 h3
  · exact exists_585 h0 h1 h2 h3
private theorem block_586_610 (n : ℕ) (hlo : 586 ≤ n) (hhi : n ≤ 610) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_586 h0 h1 h2 h3
  · exact exists_587 h0 h1 h2 h3
  · exact exists_588 h0 h1 h2 h3
  · exact exists_589 h0 h1 h2 h3
  · exact exists_590 h0 h1 h2 h3
  · exact exists_591 h0 h1 h2 h3
  · exact exists_592 h0 h1 h2 h3
  · exact exists_593 h0 h1 h2 h3
  · exact exists_594 h0 h1 h2 h3
  · exact exists_595 h0 h1 h2 h3
  · exact exists_596 h0 h1 h2 h3
  · exact exists_597 h0 h1 h2 h3
  · exact exists_598 h0 h1 h2 h3
  · exact exists_599 h0 h1 h2 h3
  · exact exists_600 h0 h1 h2 h3
  · exact exists_601 h0 h1 h2 h3
  · exact exists_602 h0 h1 h2 h3
  · exact exists_603 h0 h1 h2 h3
  · exact exists_604 h0 h1 h2 h3
  · exact exists_605 h0 h1 h2 h3
  · exact exists_606 h0 h1 h2 h3
  · exact exists_607 h0 h1 h2 h3
  · exact exists_608 h0 h1 h2 h3
  · exact exists_609 h0 h1 h2 h3
  · exact exists_610 h0 h1 h2 h3

private theorem of_range (n : ℕ) (hlo : 461 ≤ n) (hN : n ≤ 610) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.lt_or_ge n 486 with h486 | h486
  · exact block_461_485 n hlo (Nat.lt_succ_iff.mp h486) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact block_486_510 n h486 (Nat.lt_succ_iff.mp h511) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 536 with h536 | h536
  · exact block_511_535 n h511 (Nat.lt_succ_iff.mp h536) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact block_536_560 n h536 (Nat.lt_succ_iff.mp h561) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 586 with h586 | h586
  · exact block_561_585 n h561 (Nat.lt_succ_iff.mp h586) h0 h1 h2 h3
  exact block_586_610 n h586 hN h0 h1 h2 h3

def H1 : Prop := ∀ n : ℕ, 460 < n → n ≤ 610 → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 610 < n → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3
  have hl : 461 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3
  by_cases hle : n ≤ 610
  · exact h1 n hlo hle a0 a1 a2 a3
  · exact h2 n (by omega) a0 a1 a2 a3

end OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
