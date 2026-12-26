import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275471.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at b = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 (hs : ¬ (∃ u v : ℕ, 451 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 451 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 451 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 42, 15, by decide⟩ hb
private theorem exists_452 (hs : ¬ (∃ u v : ℕ, 452 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 452 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 452 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 16, by decide⟩ hs
private theorem exists_453 (hs : ¬ (∃ u v : ℕ, 453 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 453 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 453 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 32, 15, by decide⟩ hb
private theorem exists_454 (hs : ¬ (∃ u v : ℕ, 454 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 454 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 454 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 39, 17, by decide⟩ hb
private theorem exists_455 (hs : ¬ (∃ u v : ℕ, 455 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 455 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 455 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 42, 33, by decide⟩ hb
private theorem exists_456 (hs : ¬ (∃ u v : ℕ, 456 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 456 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 456 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 33, 17, by decide⟩ hb
private theorem exists_457 (hs : ¬ (∃ u v : ℕ, 457 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 457 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 457 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 21, by decide⟩ hs
private theorem exists_458 (hs : ¬ (∃ u v : ℕ, 458 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 458 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 458 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 17, by decide⟩ hs
private theorem exists_459 (hs : ¬ (∃ u v : ℕ, 459 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 459 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 459 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 34, 15, by decide⟩ hb
private theorem exists_460 (hs : ¬ (∃ u v : ℕ, 460 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 460 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 460 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 42, 31, by decide⟩ hb
private theorem exists_461 (hs : ¬ (∃ u v : ℕ, 461 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 461 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 461 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 19, by decide⟩ hs
private theorem exists_462 (hs : ¬ (∃ u v : ℕ, 462 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 462 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 462 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 38, 15, by decide⟩ hb
private theorem exists_463 (hs : ¬ (∃ u v : ℕ, 463 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 463 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 463 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 41, 31, by decide⟩ hb
private theorem exists_464 (hs : ¬ (∃ u v : ℕ, 464 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 464 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 464 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 20, by decide⟩ hs
private theorem exists_465 (hs : ¬ (∃ u v : ℕ, 465 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 465 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 465 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 40, 15, by decide⟩ hb
private theorem exists_466 (hs : ¬ (∃ u v : ℕ, 466 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 466 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 466 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 21, by decide⟩ hs
private theorem exists_467 (hs : ¬ (∃ u v : ℕ, 467 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 467 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 467 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 42, 15, by decide⟩ hb
private theorem exists_468 (hs : ¬ (∃ u v : ℕ, 468 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 468 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 468 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 18, by decide⟩ hs
private theorem exists_469 (hs : ¬ (∃ u v : ℕ, 469 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 469 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 469 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 36, 15, by decide⟩ hb
private theorem exists_470 (hs : ¬ (∃ u v : ℕ, 470 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 470 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 470 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 43, 17, by decide⟩ hb
private theorem exists_471 (hs : ¬ (∃ u v : ℕ, 471 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 471 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 471 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 43, 33, by decide⟩ hb
private theorem exists_472 (hs : ¬ (∃ u v : ℕ, 472 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 472 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 472 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 39, 17, by decide⟩ hb
private theorem exists_473 (hs : ¬ (∃ u v : ℕ, 473 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 473 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 473 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 43, 31, by decide⟩ hb
private theorem exists_474 (hs : ¬ (∃ u v : ℕ, 474 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 474 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 474 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 43, 33, by decide⟩ hb
private theorem exists_475 (hs : ¬ (∃ u v : ℕ, 475 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 475 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 475 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 33, 31, by decide⟩ hb
private theorem exists_476 (hs : ¬ (∃ u v : ℕ, 476 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 476 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 476 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 43, 17, by decide⟩ hb
private theorem exists_477 (hs : ¬ (∃ u v : ℕ, 477 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 477 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 477 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 21, by decide⟩ hs
private theorem exists_478 (hs : ¬ (∃ u v : ℕ, 478 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 478 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 478 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 42, 15, by decide⟩ hb
private theorem exists_479 (hs : ¬ (∃ u v : ℕ, 479 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 479 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 479 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 40, 31, by decide⟩ hb
private theorem exists_480 (hs : ¬ (∃ u v : ℕ, 480 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 480 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 480 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 40, 33, by decide⟩ hb
private theorem exists_481 (hs : ¬ (∃ u v : ℕ, 481 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 481 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 481 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 20, by decide⟩ hs
private theorem exists_482 (hs : ¬ (∃ u v : ℕ, 482 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 482 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 482 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 19, by decide⟩ hs
private theorem exists_483 (hs : ¬ (∃ u v : ℕ, 483 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 483 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 483 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 38, 15, by decide⟩ hb
private theorem exists_484 (hs : ¬ (∃ u v : ℕ, 484 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 484 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 484 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 22, by decide⟩ hs
private theorem exists_485 (hs : ¬ (∃ u v : ℕ, 485 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 485 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 485 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 22, by decide⟩ hs
private theorem exists_486 (hs : ¬ (∃ u v : ℕ, 486 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 486 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 486 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 44, 15, by decide⟩ hb
private theorem exists_487 (hs : ¬ (∃ u v : ℕ, 487 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 487 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 487 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 39, 31, by decide⟩ hb
private theorem exists_488 (hs : ¬ (∃ u v : ℕ, 488 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 488 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 488 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 22, by decide⟩ hs
private theorem exists_489 (hs : ¬ (∃ u v : ℕ, 489 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 489 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 489 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 44, 15, by decide⟩ hb
private theorem exists_490 (hs : ¬ (∃ u v : ℕ, 490 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 490 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 490 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 21, by decide⟩ hs
private theorem exists_491 (hs : ¬ (∃ u v : ℕ, 491 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 491 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 491 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 42, 15, by decide⟩ hb
private theorem exists_492 (hs : ¬ (∃ u v : ℕ, 492 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 492 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 492 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 39, 17, by decide⟩ hb
private theorem exists_493 (hs : ¬ (∃ u v : ℕ, 493 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 493 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 493 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 22, by decide⟩ hs
private theorem exists_494 (hs : ¬ (∃ u v : ℕ, 494 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 494 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 494 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 44, 15, by decide⟩ hb
private theorem exists_495 (hs : ¬ (∃ u v : ℕ, 495 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 495 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 495 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 43, 33, by decide⟩ hb
private theorem exists_496 (hs : ¬ (∃ u v : ℕ, 496 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 496 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 496 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 37, 97, by decide⟩ hb
private theorem exists_497 (hs : ¬ (∃ u v : ℕ, 497 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 497 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 497 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 44, 31, by decide⟩ hb
private theorem exists_498 (hs : ¬ (∃ u v : ℕ, 498 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 498 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 498 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 44, 33, by decide⟩ hb
private theorem exists_499 (hs : ¬ (∃ u v : ℕ, 499 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 499 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 499 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 43, 47, by decide⟩ hb
private theorem exists_500 (hs : ¬ (∃ u v : ℕ, 500 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 500 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 500 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 22, by decide⟩ hs
private theorem exists_501 (hs : ¬ (∃ u v : ℕ, 501 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 501 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 501 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 44, 15, by decide⟩ hb
private theorem exists_502 (hs : ¬ (∃ u v : ℕ, 502 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 502 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 502 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 44, 49, by decide⟩ hb
private theorem exists_503 (hs : ¬ (∃ u v : ℕ, 503 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 503 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 503 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 44, 31, by decide⟩ hb
private theorem exists_504 (hs : ¬ (∃ u v : ℕ, 504 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 504 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 504 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 42, 31, by decide⟩ hb
private theorem exists_505 (hs : ¬ (∃ u v : ℕ, 505 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 505 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 505 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 21, by decide⟩ hs
private theorem exists_506 (hs : ¬ (∃ u v : ℕ, 506 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 506 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 506 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 42, 15, by decide⟩ hb
private theorem exists_507 (hs : ¬ (∃ u v : ℕ, 507 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 507 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 507 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨29, 34, 33, by decide⟩ hb
private theorem exists_508 (hs : ¬ (∃ u v : ℕ, 508 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 508 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 508 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 45, 17, by decide⟩ hb
private theorem exists_509 (hs : ¬ (∃ u v : ℕ, 509 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 509 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 509 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 22, by decide⟩ hs
private theorem exists_510 (hs : ¬ (∃ u v : ℕ, 510 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 510 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 510 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 44, 15, by decide⟩ hb
private theorem exists_511 (hs : ¬ (∃ u v : ℕ, 511 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 511 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 511 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 44, 31, by decide⟩ hb
private theorem exists_512 (hs : ¬ (∃ u v : ℕ, 512 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 512 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 512 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 16, by decide⟩ hs
private theorem exists_513 (hs : ¬ (∃ u v : ℕ, 513 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 513 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 513 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨32, 32, 15, by decide⟩ hb
private theorem exists_514 (hs : ¬ (∃ u v : ℕ, 514 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 514 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 514 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 17, by decide⟩ hs
private theorem exists_515 (hs : ¬ (∃ u v : ℕ, 515 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 515 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 515 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 34, 15, by decide⟩ hb
private theorem exists_516 (hs : ¬ (∃ u v : ℕ, 516 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 516 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 516 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 36, 79, by decide⟩ hb
private theorem exists_517 (hs : ¬ (∃ u v : ℕ, 517 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 517 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 517 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 45, 31, by decide⟩ hb
private theorem exists_518 (hs : ¬ (∃ u v : ℕ, 518 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 518 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 518 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨29, 35, 17, by decide⟩ hb
private theorem exists_519 (hs : ¬ (∃ u v : ℕ, 519 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 519 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 519 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 43, 33, by decide⟩ hb
private theorem exists_520 (hs : ¬ (∃ u v : ℕ, 520 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 520 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 520 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 22, by decide⟩ hs
private theorem exists_521 (hs : ¬ (∃ u v : ℕ, 521 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 521 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 521 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 20, by decide⟩ hs
private theorem exists_522 (hs : ¬ (∃ u v : ℕ, 522 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 522 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 522 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 21, by decide⟩ hs
private theorem exists_523 (hs : ¬ (∃ u v : ℕ, 523 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 523 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 523 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 42, 15, by decide⟩ hb
private theorem exists_524 (hs : ¬ (∃ u v : ℕ, 524 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 524 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 524 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 38, 31, by decide⟩ hb
private theorem exists_525 (hs : ¬ (∃ u v : ℕ, 525 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 525 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 525 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 38, 33, by decide⟩ hb
private theorem exists_526 (hs : ¬ (∃ u v : ℕ, 526 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 526 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 526 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 37, 17, by decide⟩ hb
private theorem exists_527 (hs : ¬ (∃ u v : ℕ, 527 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 527 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 527 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 41, 31, by decide⟩ hb
private theorem exists_528 (hs : ¬ (∃ u v : ℕ, 528 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 528 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 528 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 45, 17, by decide⟩ hb
private theorem exists_529 (hs : ¬ (∃ u v : ℕ, 529 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 529 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 529 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 23, by decide⟩ hs
private theorem exists_530 (hs : ¬ (∃ u v : ℕ, 530 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 530 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 530 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 23, by decide⟩ hs
private theorem exists_531 (hs : ¬ (∃ u v : ℕ, 531 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 531 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 531 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 46, 15, by decide⟩ hb
private theorem exists_532 (hs : ¬ (∃ u v : ℕ, 532 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 532 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 532 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 41, 17, by decide⟩ hb
private theorem exists_533 (hs : ¬ (∃ u v : ℕ, 533 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 533 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 533 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 23, by decide⟩ hs
private theorem exists_534 (hs : ¬ (∃ u v : ℕ, 534 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 534 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 534 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 46, 15, by decide⟩ hb
private theorem exists_535 (hs : ¬ (∃ u v : ℕ, 535 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 535 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 535 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨32, 33, 31, by decide⟩ hb
private theorem exists_536 (hs : ¬ (∃ u v : ℕ, 536 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 536 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 536 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 43, 17, by decide⟩ hb
private theorem exists_537 (hs : ¬ (∃ u v : ℕ, 537 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 537 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 537 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 46, 33, by decide⟩ hb
private theorem exists_538 (hs : ¬ (∃ u v : ℕ, 538 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 538 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 538 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 23, by decide⟩ hs
private theorem exists_539 (hs : ¬ (∃ u v : ℕ, 539 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 539 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 539 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 46, 15, by decide⟩ hb
private theorem exists_540 (hs : ¬ (∃ u v : ℕ, 540 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 540 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 540 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 40, 33, by decide⟩ hb
private theorem exists_541 (hs : ¬ (∃ u v : ℕ, 541 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 541 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 541 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 21, by decide⟩ hs
private theorem exists_542 (hs : ¬ (∃ u v : ℕ, 542 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 542 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 542 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 42, 15, by decide⟩ hb
private theorem exists_543 (hs : ¬ (∃ u v : ℕ, 543 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 543 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 543 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 46, 33, by decide⟩ hb
private theorem exists_544 (hs : ¬ (∃ u v : ℕ, 544 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 544 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 544 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 20, by decide⟩ hs
private theorem exists_545 (hs : ¬ (∃ u v : ℕ, 545 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 545 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 545 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 23, by decide⟩ hs
private theorem exists_546 (hs : ¬ (∃ u v : ℕ, 546 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 546 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 546 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 46, 15, by decide⟩ hb
private theorem exists_547 (hs : ¬ (∃ u v : ℕ, 547 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 547 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 547 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 44, 31, by decide⟩ hb
private theorem exists_548 (hs : ¬ (∃ u v : ℕ, 548 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 548 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 548 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 22, by decide⟩ hs
private theorem exists_549 (hs : ¬ (∃ u v : ℕ, 549 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 549 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 549 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 18, by decide⟩ hs
private theorem exists_550 (hs : ¬ (∃ u v : ℕ, 550 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 550 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 550 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 36, 15, by decide⟩ hb
private theorem exists_551 (hs : ¬ (∃ u v : ℕ, 551 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 551 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 551 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 43, 33, by decide⟩ hb
private theorem exists_552 (hs : ¬ (∃ u v : ℕ, 552 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 552 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 552 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 35, 159, by decide⟩ hb
private theorem exists_553 (hs : ¬ (∃ u v : ℕ, 553 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 553 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 553 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 45, 47, by decide⟩ hb
private theorem exists_554 (hs : ¬ (∃ u v : ℕ, 554 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 554 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 554 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 23, by decide⟩ hs
private theorem exists_555 (hs : ¬ (∃ u v : ℕ, 555 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 555 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 555 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 46, 15, by decide⟩ hb
private theorem exists_556 (hs : ¬ (∃ u v : ℕ, 556 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 556 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 556 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 47, 17, by decide⟩ hb
private theorem exists_557 (hs : ¬ (∃ u v : ℕ, 557 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 557 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 557 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 19, by decide⟩ hs
private theorem exists_558 (hs : ¬ (∃ u v : ℕ, 558 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 558 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 558 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 38, 15, by decide⟩ hb
private theorem exists_559 (hs : ¬ (∃ u v : ℕ, 559 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 559 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 559 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 47, 31, by decide⟩ hb
private theorem exists_560 (hs : ¬ (∃ u v : ℕ, 560 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 560 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 560 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 47, 17, by decide⟩ hb
private theorem exists_561 (hs : ¬ (∃ u v : ℕ, 561 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 561 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 561 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 47, 33, by decide⟩ hb
private theorem exists_562 (hs : ¬ (∃ u v : ℕ, 562 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 562 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 562 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 21, by decide⟩ hs
private theorem exists_563 (hs : ¬ (∃ u v : ℕ, 563 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 563 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 563 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 42, 15, by decide⟩ hb
private theorem exists_564 (hs : ¬ (∃ u v : ℕ, 564 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 564 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 564 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 45, 17, by decide⟩ hb
private theorem exists_565 (hs : ¬ (∃ u v : ℕ, 565 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 565 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 565 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 23, by decide⟩ hs
private theorem exists_566 (hs : ¬ (∃ u v : ℕ, 566 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 566 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 566 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 46, 15, by decide⟩ hb
private theorem exists_567 (hs : ¬ (∃ u v : ℕ, 567 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 567 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 567 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 46, 33, by decide⟩ hb
private theorem exists_568 (hs : ¬ (∃ u v : ℕ, 568 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 568 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 568 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 47, 31, by decide⟩ hb
private theorem exists_569 (hs : ¬ (∃ u v : ℕ, 569 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 569 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 569 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 20, by decide⟩ hs
private theorem exists_570 (hs : ¬ (∃ u v : ℕ, 570 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 570 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 570 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 40, 15, by decide⟩ hb
private theorem exists_571 (hs : ¬ (∃ u v : ℕ, 571 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 571 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 571 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 41, 31, by decide⟩ hb
private theorem exists_572 (hs : ¬ (∃ u v : ℕ, 572 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 572 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 572 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 41, 33, by decide⟩ hb
private theorem exists_573 (hs : ¬ (∃ u v : ℕ, 573 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 573 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 573 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 0, 271, by decide⟩ hb
private theorem exists_574 (hs : ¬ (∃ u v : ℕ, 574 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 574 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 574 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 47, 17, by decide⟩ hb
private theorem exists_575 (hs : ¬ (∃ u v : ℕ, 575 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 575 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 575 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 47, 31, by decide⟩ hb
private theorem exists_576 (hs : ¬ (∃ u v : ℕ, 576 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 576 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 576 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 24, by decide⟩ hs
private theorem exists_577 (hs : ¬ (∃ u v : ℕ, 577 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 577 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 577 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 24, by decide⟩ hs
private theorem exists_578 (hs : ¬ (∃ u v : ℕ, 578 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 578 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 578 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 23, by decide⟩ hs
private theorem exists_579 (hs : ¬ (∃ u v : ℕ, 579 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 579 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 579 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 46, 15, by decide⟩ hb
private theorem exists_580 (hs : ¬ (∃ u v : ℕ, 580 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 580 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 580 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 24, by decide⟩ hs
private theorem exists_581 (hs : ¬ (∃ u v : ℕ, 581 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 581 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 581 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 48, 15, by decide⟩ hb
private theorem exists_582 (hs : ¬ (∃ u v : ℕ, 582 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 582 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 582 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 44, 33, by decide⟩ hb
private theorem exists_583 (hs : ¬ (∃ u v : ℕ, 583 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 583 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 583 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 48, 31, by decide⟩ hb
private theorem exists_584 (hs : ¬ (∃ u v : ℕ, 584 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 584 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 584 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 22, by decide⟩ hs
private theorem exists_585 (hs : ¬ (∃ u v : ℕ, 585 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 585 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 585 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 24, by decide⟩ hs
private theorem exists_586 (hs : ¬ (∃ u v : ℕ, 586 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 586 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 586 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 19, by decide⟩ hs
private theorem exists_587 (hs : ¬ (∃ u v : ℕ, 587 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 587 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 587 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 38, 15, by decide⟩ hb
private theorem exists_588 (hs : ¬ (∃ u v : ℕ, 588 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 588 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 588 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 45, 97, by decide⟩ hb
private theorem exists_589 (hs : ¬ (∃ u v : ℕ, 589 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 589 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 589 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 48, 31, by decide⟩ hb
private theorem exists_590 (hs : ¬ (∃ u v : ℕ, 590 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 590 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 590 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 43, 31, by decide⟩ hb
private theorem exists_591 (hs : ¬ (∃ u v : ℕ, 591 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 591 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 591 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 43, 33, by decide⟩ hb
private theorem exists_592 (hs : ¬ (∃ u v : ℕ, 592 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 592 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 592 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 24, by decide⟩ hs
private theorem exists_593 (hs : ¬ (∃ u v : ℕ, 593 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 593 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 593 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 23, by decide⟩ hs
private theorem exists_594 (hs : ¬ (∃ u v : ℕ, 594 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 594 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 594 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 46, 15, by decide⟩ hb
private theorem exists_595 (hs : ¬ (∃ u v : ℕ, 595 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 595 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 595 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 48, 31, by decide⟩ hb
private theorem exists_596 (hs : ¬ (∃ u v : ℕ, 596 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 596 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 596 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 20, by decide⟩ hs
private theorem exists_597 (hs : ¬ (∃ u v : ℕ, 597 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 597 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 597 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 40, 15, by decide⟩ hb
private theorem exists_598 (hs : ¬ (∃ u v : ℕ, 598 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 598 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 598 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 45, 17, by decide⟩ hb
private theorem exists_599 (hs : ¬ (∃ u v : ℕ, 599 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 599 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 599 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 47, 47, by decide⟩ hb
private theorem exists_600 (hs : ¬ (∃ u v : ℕ, 600 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 600 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 600 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 43, 111, by decide⟩ hb

private theorem block_451_475 (b : ℕ) (hlo : 451 ≤ b) (hhi : b ≤ 475) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_476_500 (b : ℕ) (hlo : 476 ≤ b) (hhi : b ≤ 500) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_501_525 (b : ℕ) (hlo : 501 ≤ b) (hhi : b ≤ 525) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_526_550 (b : ℕ) (hlo : 526 ≤ b) (hhi : b ≤ 550) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_551_575 (b : ℕ) (hlo : 551 ≤ b) (hhi : b ≤ 575) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_576_600 (b : ℕ) (hlo : 576 ≤ b) (hhi : b ≤ 600) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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

private theorem of_range (b : ℕ) (hlo : 451 ≤ b) (hN : b ≤ 600) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  rcases Nat.lt_or_ge b 476 with h476 | h476
  · exact block_451_475 b hlo (Nat.lt_succ_iff.mp h476) h0 h1
  rcases Nat.lt_or_ge b 501 with h501 | h501
  · exact block_476_500 b h476 (Nat.lt_succ_iff.mp h501) h0 h1
  rcases Nat.lt_or_ge b 526 with h526 | h526
  · exact block_501_525 b h501 (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge b 551 with h551 | h551
  · exact block_526_550 b h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge b 576 with h576 | h576
  · exact block_551_575 b h551 (Nat.lt_succ_iff.mp h576) h0 h1
  exact block_576_600 b h576 hN h0 h1

def H1 : Prop := ∀ b : ℕ, 450 < b → b ≤ 600 → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

def H2 : Prop := ∀ b : ℕ, 600 < b → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

theorem H1_holds : H1 := by
  intro b hlo hhi h0 h1
  have hl : 451 ≤ b := by omega
  exact of_range b hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo a0 a1
  by_cases hle : b ≤ 600
  · exact h1 b hlo hle a0 a1
  · exact h2 b (by omega) a0 a1

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
