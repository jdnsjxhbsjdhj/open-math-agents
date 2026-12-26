import OMAReductions.R_oeis_a262941_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262941.R1.H2.R1.H1.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1

private theorem exists_501 (_hp : 0 < 501) (he : Even 501) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 501 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_502 (_hp : 0 < 502) (he : Even 502) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 502 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 3, 30, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_503 (_hp : 0 < 503) (he : Even 503) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 503 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_504 (_hp : 0 < 504) (he : Even 504) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 504 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 31, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_505 (_hp : 0 < 505) (he : Even 505) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 505 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_506 (_hp : 0 < 506) (he : Even 506) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 506 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_507 (_hp : 0 < 507) (he : Even 507) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 507 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_508 (_hp : 0 < 508) (he : Even 508) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 508 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 6, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_509 (_hp : 0 < 509) (he : Even 509) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 509 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_510 (_hp : 0 < 510) (he : Even 510) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 510 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 13, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_511 (_hp : 0 < 511) (he : Even 511) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 511 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_512 (_hp : 0 < 512) (he : Even 512) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 512 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 14, 15, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_513 (_hp : 0 < 513) (he : Even 513) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 513 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_514 (_hp : 0 < 514) (he : Even 514) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 514 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 31, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_515 (_hp : 0 < 515) (he : Even 515) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 515 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_516 (_hp : 0 < 516) (he : Even 516) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 516 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 15, 11, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_517 (_hp : 0 < 517) (he : Even 517) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 517 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_518 (_hp : 0 < 518) (he : Even 518) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 518 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_519 (_hp : 0 < 519) (he : Even 519) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 519 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_520 (_hp : 0 < 520) (he : Even 520) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 520 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 10, 15, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_521 (_hp : 0 < 521) (he : Even 521) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 521 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_522 (_hp : 0 < 522) (he : Even 522) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 522 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 16, 4, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_523 (_hp : 0 < 523) (he : Even 523) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 523 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_524 (_hp : 0 < 524) (he : Even 524) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 524 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 2, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_525 (_hp : 0 < 525) (he : Even 525) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 525 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_526 (_hp : 0 < 526) (he : Even 526) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 526 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_527 (_hp : 0 < 527) (he : Even 527) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 527 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_528 (_hp : 0 < 528) (he : Even 528) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 528 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_529 (_hp : 0 < 529) (he : Even 529) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 529 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_530 (_hp : 0 < 530) (he : Even 530) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 530 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_531 (_hp : 0 < 531) (he : Even 531) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 531 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_532 (_hp : 0 < 532) (he : Even 532) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 532 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 1, 32, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_533 (_hp : 0 < 533) (he : Even 533) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 533 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_534 (_hp : 0 < 534) (he : Even 534) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 534 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_535 (_hp : 0 < 535) (he : Even 535) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 535 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_536 (_hp : 0 < 536) (he : Even 536) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 536 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_537 (_hp : 0 < 537) (he : Even 537) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 537 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_538 (_hp : 0 < 538) (he : Even 538) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 538 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 6, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_539 (_hp : 0 < 539) (he : Even 539) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 539 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_540 (_hp : 0 < 540) (he : Even 540) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 540 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_541 (_hp : 0 < 541) (he : Even 541) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 541 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_542 (_hp : 0 < 542) (he : Even 542) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 542 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_543 (_hp : 0 < 543) (he : Even 543) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 543 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_544 (_hp : 0 < 544) (he : Even 544) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 544 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 2, 32, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_545 (_hp : 0 < 545) (he : Even 545) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 545 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_546 (_hp : 0 < 546) (he : Even 546) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 546 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_547 (_hp : 0 < 547) (he : Even 547) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 547 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_548 (_hp : 0 < 548) (he : Even 548) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 548 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_549 (_hp : 0 < 549) (he : Even 549) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 549 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_550 (_hp : 0 < 550) (he : Even 550) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 550 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 6, 28, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_551 (_hp : 0 < 551) (he : Even 551) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 551 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_552 (_hp : 0 < 552) (he : Even 552) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 552 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_553 (_hp : 0 < 553) (he : Even 553) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 553 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_554 (_hp : 0 < 554) (he : Even 554) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 554 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 10, 17, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_555 (_hp : 0 < 555) (he : Even 555) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 555 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_556 (_hp : 0 < 556) (he : Even 556) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 556 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 8, 24, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_557 (_hp : 0 < 557) (he : Even 557) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 557 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_558 (_hp : 0 < 558) (he : Even 558) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 558 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 16, 9, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_559 (_hp : 0 < 559) (he : Even 559) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 559 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_560 (_hp : 0 < 560) (he : Even 560) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 560 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_561 (_hp : 0 < 561) (he : Even 561) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 561 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_562 (_hp : 0 < 562) (he : Even 562) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 562 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 11, 12, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_563 (_hp : 0 < 563) (he : Even 563) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 563 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_564 (_hp : 0 < 564) (he : Even 564) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 564 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_565 (_hp : 0 < 565) (he : Even 565) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 565 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_566 (_hp : 0 < 566) (he : Even 566) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 566 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 1, 33, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_567 (_hp : 0 < 567) (he : Even 567) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 567 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_568 (_hp : 0 < 568) (he : Even 568) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 568 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 31, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_569 (_hp : 0 < 569) (he : Even 569) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 569 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_570 (_hp : 0 < 570) (he : Even 570) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 570 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 15, 15, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_571 (_hp : 0 < 571) (he : Even 571) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 571 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_572 (_hp : 0 < 572) (he : Even 572) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 572 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 10, 18, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_573 (_hp : 0 < 573) (he : Even 573) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 573 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_574 (_hp : 0 < 574) (he : Even 574) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 574 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 7, 27, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_575 (_hp : 0 < 575) (he : Even 575) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 575 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_576 (_hp : 0 < 576) (he : Even 576) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 576 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 11, 13, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_577 (_hp : 0 < 577) (he : Even 577) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 577 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_578 (_hp : 0 < 578) (he : Even 578) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 578 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_579 (_hp : 0 < 579) (he : Even 579) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 579 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_580 (_hp : 0 < 580) (he : Even 580) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 580 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 33, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_581 (_hp : 0 < 581) (he : Even 581) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 581 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_582 (_hp : 0 < 582) (he : Even 582) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 582 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 14, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_583 (_hp : 0 < 583) (he : Even 583) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 583 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_584 (_hp : 0 < 584) (he : Even 584) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 584 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 17, 3, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_585 (_hp : 0 < 585) (he : Even 585) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 585 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_586 (_hp : 0 < 586) (he : Even 586) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 586 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 15, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_587 (_hp : 0 < 587) (he : Even 587) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 587 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_588 (_hp : 0 < 588) (he : Even 588) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 588 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_589 (_hp : 0 < 589) (he : Even 589) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 589 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_590 (_hp : 0 < 590) (he : Even 590) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 590 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 16, 12, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_591 (_hp : 0 < 591) (he : Even 591) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 591 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_592 (_hp : 0 < 592) (he : Even 592) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 592 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 4, 32, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_593 (_hp : 0 < 593) (he : Even 593) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 593 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_594 (_hp : 0 < 594) (he : Even 594) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 594 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 31, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_595 (_hp : 0 < 595) (he : Even 595) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 595 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_596 (_hp : 0 < 596) (he : Even 596) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 596 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 5, 31, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_597 (_hp : 0 < 597) (he : Even 597) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 597 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_598 (_hp : 0 < 598) (he : Even 598) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 598 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 1, 34, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_599 (_hp : 0 < 599) (he : Even 599) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 599 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_600 (_hp : 0 < 600) (he : Even 600) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 600 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_601 (_hp : 0 < 601) (he : Even 601) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 601 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_602 (_hp : 0 < 602) (he : Even 602) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 602 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 14, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_603 (_hp : 0 < 603) (he : Even 603) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 603 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_604 (_hp : 0 < 604) (he : Even 604) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 604 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 11, 15, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_605 (_hp : 0 < 605) (he : Even 605) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 605 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_606 (_hp : 0 < 606) (he : Even 606) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 606 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_607 (_hp : 0 < 607) (he : Even 607) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 607 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_608 (_hp : 0 < 608) (he : Even 608) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 608 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 8, 26, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_609 (_hp : 0 < 609) (he : Even 609) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 609 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_610 (_hp : 0 < 610) (he : Even 610) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 610 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 10, 20, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_611 (_hp : 0 < 611) (he : Even 611) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 611 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_612 (_hp : 0 < 612) (he : Even 612) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 612 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 12, 8, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_613 (_hp : 0 < 613) (he : Even 613) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 613 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_614 (_hp : 0 < 614) (he : Even 614) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 614 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_615 (_hp : 0 < 615) (he : Even 615) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 615 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_616 (_hp : 0 < 616) (he : Even 616) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 616 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 6, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_617 (_hp : 0 < 617) (he : Even 617) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 617 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_618 (_hp : 0 < 618) (he : Even 618) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 618 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 16, 14, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_619 (_hp : 0 < 619) (he : Even 619) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 619 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_620 (_hp : 0 < 620) (he : Even 620) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 620 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_621 (_hp : 0 < 621) (he : Even 621) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 621 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_622 (_hp : 0 < 622) (he : Even 622) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 622 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 15, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_623 (_hp : 0 < 623) (he : Even 623) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 623 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_624 (_hp : 0 < 624) (he : Even 624) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 624 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 31, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_625 (_hp : 0 < 625) (he : Even 625) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 625 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_626 (_hp : 0 < 626) (he : Even 626) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 626 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 32, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_627 (_hp : 0 < 627) (he : Even 627) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 627 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_628 (_hp : 0 < 628) (he : Even 628) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 628 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 5, 32, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_629 (_hp : 0 < 629) (he : Even 629) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 629 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_630 (_hp : 0 < 630) (he : Even 630) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 630 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 35, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_631 (_hp : 0 < 631) (he : Even 631) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 631 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_632 (_hp : 0 < 632) (he : Even 632) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 632 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 35, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_633 (_hp : 0 < 633) (he : Even 633) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 633 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_634 (_hp : 0 < 634) (he : Even 634) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 634 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 1, 35, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_635 (_hp : 0 < 635) (he : Even 635) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 635 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_636 (_hp : 0 < 636) (he : Even 636) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 636 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_637 (_hp : 0 < 637) (he : Even 637) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 637 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_638 (_hp : 0 < 638) (he : Even 638) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 638 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 35, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_639 (_hp : 0 < 639) (he : Even 639) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 639 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_640 (_hp : 0 < 640) (he : Even 640) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 640 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 15, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_641 (_hp : 0 < 641) (he : Even 641) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 641 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_642 (_hp : 0 < 642) (he : Even 642) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 642 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 12, 11, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_643 (_hp : 0 < 643) (he : Even 643) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 643 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_644 (_hp : 0 < 644) (he : Even 644) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 644 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 17, 11, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_645 (_hp : 0 < 645) (he : Even 645) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 645 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_646 (_hp : 0 < 646) (he : Even 646) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 646 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 0, 2, 35, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_647 (_hp : 0 < 647) (he : Even 647) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 647 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_648 (_hp : 0 < 648) (he : Even 648) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 648 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 35, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_649 (_hp : 0 < 649) (he : Even 649) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 649 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_650 (_hp : 0 < 650) (he : Even 650) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 650 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 18, 1, Or.inl rfl, by norm_num, by norm_num⟩

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 0 < n) (h1 : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 0 < n) (h1 : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 0 < n) (h1 : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 0 < n) (h1 : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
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
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 0 < n) (h1 : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 0 < n) (h1 : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : 0 < n) (h1 : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0 h1
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0 h1
  exact block_626_650 n h626 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → 0 < n → Even n → ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

def H2 : Prop := ∀ n : ℕ, 650 < n → 0 < n → Even n → ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a262941_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1
