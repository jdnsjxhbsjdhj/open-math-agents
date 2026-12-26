import OMAReductions.R_oeis_a387947_R3_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R3.H1.R1.H2.R1 at m = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a387947_R3_H1_R1_H2_R1_H2_R1

private theorem exists_501 (ho : Odd 501) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 501 ∧ 501 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 501 ∧ 501 ∣ a * (2 * b + a) :=
  absurd ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_502 (ho : Odd 502) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 502 ∧ 502 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 502 ∧ 502 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_503 (ho : Odd 503) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 503 ∧ 503 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 503 ∧ 503 ∣ a * (2 * b + a) :=
  absurd ⟨503, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_504 (ho : Odd 504) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 504 ∧ 504 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 504 ∧ 504 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_505 (ho : Odd 505) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 505 ∧ 505 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 505 ∧ 505 ∣ a * (2 * b + a) :=
  ⟨5, 48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (ho : Odd 506) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 506 ∧ 506 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 506 ∧ 506 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_507 (ho : Odd 507) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 507 ∧ 507 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 507 ∧ 507 ∣ a * (2 * b + a) :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (ho : Odd 508) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 508 ∧ 508 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 508 ∧ 508 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_509 (ho : Odd 509) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 509 ∧ 509 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 509 ∧ 509 ∣ a * (2 * b + a) :=
  absurd ⟨509, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_510 (ho : Odd 510) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 510 ∧ 510 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 510 ∧ 510 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_511 (ho : Odd 511) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 511 ∧ 511 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 511 ∧ 511 ∣ a * (2 * b + a) :=
  ⟨7, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (ho : Odd 512) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 512 ∧ 512 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 512 ∧ 512 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_513 (ho : Odd 513) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 513 ∧ 513 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 513 ∧ 513 ∣ a * (2 * b + a) :=
  ⟨6, 168, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (ho : Odd 514) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 514 ∧ 514 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 514 ∧ 514 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_515 (ho : Odd 515) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 515 ∧ 515 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 515 ∧ 515 ∣ a * (2 * b + a) :=
  ⟨30, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (ho : Odd 516) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 516 ∧ 516 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 516 ∧ 516 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_517 (ho : Odd 517) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 517 ∧ 517 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 517 ∧ 517 ∣ a * (2 * b + a) :=
  ⟨11, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (ho : Odd 518) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 518 ∧ 518 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 518 ∧ 518 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_519 (ho : Odd 519) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 519 ∧ 519 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 519 ∧ 519 ∣ a * (2 * b + a) :=
  absurd ⟨173, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_520 (ho : Odd 520) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 520 ∧ 520 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 520 ∧ 520 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_521 (ho : Odd 521) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 521 ∧ 521 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 521 ∧ 521 ∣ a * (2 * b + a) :=
  absurd ⟨521, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_522 (ho : Odd 522) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 522 ∧ 522 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 522 ∧ 522 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_523 (ho : Odd 523) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 523 ∧ 523 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 523 ∧ 523 ∣ a * (2 * b + a) :=
  absurd ⟨523, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_524 (ho : Odd 524) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 524 ∧ 524 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 524 ∧ 524 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_525 (ho : Odd 525) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 525 ∧ 525 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 525 ∧ 525 ∣ a * (2 * b + a) :=
  ⟨3, 86, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (ho : Odd 526) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 526 ∧ 526 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 526 ∧ 526 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_527 (ho : Odd 527) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 527 ∧ 527 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 527 ∧ 527 ∣ a * (2 * b + a) :=
  ⟨17, 69, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (ho : Odd 528) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 528 ∧ 528 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 528 ∧ 528 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_529 (ho : Odd 529) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 529 ∧ 529 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 529 ∧ 529 ∣ a * (2 * b + a) :=
  ⟨46, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (ho : Odd 530) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 530 ∧ 530 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 530 ∧ 530 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_531 (ho : Odd 531) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 531 ∧ 531 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 531 ∧ 531 ∣ a * (2 * b + a) :=
  ⟨15, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (ho : Odd 532) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 532 ∧ 532 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 532 ∧ 532 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_533 (ho : Odd 533) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 533 ∧ 533 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 533 ∧ 533 ∣ a * (2 * b + a) :=
  absurd ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_534 (ho : Odd 534) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 534 ∧ 534 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 534 ∧ 534 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_535 (ho : Odd 535) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 535 ∧ 535 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 535 ∧ 535 ∣ a * (2 * b + a) :=
  absurd ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_536 (ho : Odd 536) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 536 ∧ 536 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 536 ∧ 536 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_537 (ho : Odd 537) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 537 ∧ 537 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 537 ∧ 537 ∣ a * (2 * b + a) :=
  absurd ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_538 (ho : Odd 538) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 538 ∧ 538 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 538 ∧ 538 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_539 (ho : Odd 539) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 539 ∧ 539 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 539 ∧ 539 ∣ a * (2 * b + a) :=
  ⟨28, 140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (ho : Odd 540) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 540 ∧ 540 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 540 ∧ 540 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_541 (ho : Odd 541) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 541 ∧ 541 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 541 ∧ 541 ∣ a * (2 * b + a) :=
  absurd ⟨541, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_542 (ho : Odd 542) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 542 ∧ 542 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 542 ∧ 542 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_543 (ho : Odd 543) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 543 ∧ 543 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 543 ∧ 543 ∣ a * (2 * b + a) :=
  ⟨9, 86, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (ho : Odd 544) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 544 ∧ 544 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 544 ∧ 544 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_545 (ho : Odd 545) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 545 ∧ 545 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 545 ∧ 545 ∣ a * (2 * b + a) :=
  ⟨20, 99, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (ho : Odd 546) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 546 ∧ 546 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 546 ∧ 546 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_547 (ho : Odd 547) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 547 ∧ 547 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 547 ∧ 547 ∣ a * (2 * b + a) :=
  absurd ⟨547, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_548 (ho : Odd 548) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 548 ∧ 548 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 548 ∧ 548 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_549 (ho : Odd 549) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 549 ∧ 549 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 549 ∧ 549 ∣ a * (2 * b + a) :=
  ⟨9, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (ho : Odd 550) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 550 ∧ 550 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 550 ∧ 550 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_551 (ho : Odd 551) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 551 ∧ 551 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 551 ∧ 551 ∣ a * (2 * b + a) :=
  ⟨19, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (ho : Odd 552) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 552 ∧ 552 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 552 ∧ 552 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_553 (ho : Odd 553) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 553 ∧ 553 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 553 ∧ 553 ∣ a * (2 * b + a) :=
  absurd ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_554 (ho : Odd 554) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 554 ∧ 554 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 554 ∧ 554 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_555 (ho : Odd 555) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 555 ∧ 555 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 555 ∧ 555 ∣ a * (2 * b + a) :=
  ⟨12, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (ho : Odd 556) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 556 ∧ 556 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 556 ∧ 556 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_557 (ho : Odd 557) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 557 ∧ 557 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 557 ∧ 557 ∣ a * (2 * b + a) :=
  absurd ⟨557, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_558 (ho : Odd 558) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 558 ∧ 558 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 558 ∧ 558 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_559 (ho : Odd 559) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 559 ∧ 559 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 559 ∧ 559 ∣ a * (2 * b + a) :=
  ⟨13, 230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (ho : Odd 560) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 560 ∧ 560 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 560 ∧ 560 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_561 (ho : Odd 561) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 561 ∧ 561 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 561 ∧ 561 ∣ a * (2 * b + a) :=
  ⟨9, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (ho : Odd 562) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 562 ∧ 562 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 562 ∧ 562 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_563 (ho : Odd 563) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 563 ∧ 563 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 563 ∧ 563 ∣ a * (2 * b + a) :=
  absurd ⟨563, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_564 (ho : Odd 564) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 564 ∧ 564 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 564 ∧ 564 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_565 (ho : Odd 565) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 565 ∧ 565 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 565 ∧ 565 ∣ a * (2 * b + a) :=
  ⟨10, 221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (ho : Odd 566) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 566 ∧ 566 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 566 ∧ 566 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_567 (ho : Odd 567) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 567 ∧ 567 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 567 ∧ 567 ∣ a * (2 * b + a) :=
  ⟨9, 90, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (ho : Odd 568) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 568 ∧ 568 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 568 ∧ 568 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_569 (ho : Odd 569) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 569 ∧ 569 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 569 ∧ 569 ∣ a * (2 * b + a) :=
  absurd ⟨569, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_570 (ho : Odd 570) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 570 ∧ 570 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 570 ∧ 570 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_571 (ho : Odd 571) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 571 ∧ 571 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 571 ∧ 571 ∣ a * (2 * b + a) :=
  absurd ⟨571, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_572 (ho : Odd 572) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 572 ∧ 572 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 572 ∧ 572 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_573 (ho : Odd 573) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 573 ∧ 573 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 573 ∧ 573 ∣ a * (2 * b + a) :=
  absurd ⟨191, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_574 (ho : Odd 574) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 574 ∧ 574 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 574 ∧ 574 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_575 (ho : Odd 575) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 575 ∧ 575 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 575 ∧ 575 ∣ a * (2 * b + a) :=
  ⟨15, 50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (ho : Odd 576) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 576 ∧ 576 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 576 ∧ 576 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_577 (ho : Odd 577) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 577 ∧ 577 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 577 ∧ 577 ∣ a * (2 * b + a) :=
  absurd ⟨577, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_578 (ho : Odd 578) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 578 ∧ 578 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 578 ∧ 578 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_579 (ho : Odd 579) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 579 ∧ 579 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 579 ∧ 579 ∣ a * (2 * b + a) :=
  ⟨3, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (ho : Odd 580) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 580 ∧ 580 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 580 ∧ 580 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_581 (ho : Odd 581) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 581 ∧ 581 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 581 ∧ 581 ∣ a * (2 * b + a) :=
  ⟨21, 114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (ho : Odd 582) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 582 ∧ 582 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 582 ∧ 582 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_583 (ho : Odd 583) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 583 ∧ 583 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 583 ∧ 583 ∣ a * (2 * b + a) :=
  ⟨33, 63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (ho : Odd 584) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 584 ∧ 584 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 584 ∧ 584 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_585 (ho : Odd 585) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 585 ∧ 585 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 585 ∧ 585 ∣ a * (2 * b + a) :=
  ⟨3, 96, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (ho : Odd 586) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 586 ∧ 586 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 586 ∧ 586 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_587 (ho : Odd 587) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 587 ∧ 587 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 587 ∧ 587 ∣ a * (2 * b + a) :=
  absurd ⟨587, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_588 (ho : Odd 588) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 588 ∧ 588 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 588 ∧ 588 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_589 (ho : Odd 589) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 589 ∧ 589 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 589 ∧ 589 ∣ a * (2 * b + a) :=
  ⟨19, 254, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (ho : Odd 590) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 590 ∧ 590 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 590 ∧ 590 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_591 (ho : Odd 591) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 591 ∧ 591 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 591 ∧ 591 ∣ a * (2 * b + a) :=
  absurd ⟨197, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_592 (ho : Odd 592) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 592 ∧ 592 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 592 ∧ 592 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_593 (ho : Odd 593) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 593 ∧ 593 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 593 ∧ 593 ∣ a * (2 * b + a) :=
  absurd ⟨593, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_594 (ho : Odd 594) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 594 ∧ 594 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 594 ∧ 594 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_595 (ho : Odd 595) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 595 ∧ 595 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 595 ∧ 595 ∣ a * (2 * b + a) :=
  ⟨7, 209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (ho : Odd 596) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 596 ∧ 596 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 596 ∧ 596 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_597 (ho : Odd 597) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 597 ∧ 597 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 597 ∧ 597 ∣ a * (2 * b + a) :=
  ⟨27, 86, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (ho : Odd 598) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 598 ∧ 598 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 598 ∧ 598 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_599 (ho : Odd 599) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 599 ∧ 599 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 599 ∧ 599 ∣ a * (2 * b + a) :=
  absurd ⟨599, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_600 (ho : Odd 600) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 600 ∧ 600 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 600 ∧ 600 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_601 (ho : Odd 601) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 601 ∧ 601 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 601 ∧ 601 ∣ a * (2 * b + a) :=
  absurd ⟨601, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_602 (ho : Odd 602) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 602 ∧ 602 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 602 ∧ 602 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_603 (ho : Odd 603) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 603 ∧ 603 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 603 ∧ 603 ∣ a * (2 * b + a) :=
  ⟨6, 198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (ho : Odd 604) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 604 ∧ 604 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 604 ∧ 604 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_605 (ho : Odd 605) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 605 ∧ 605 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 605 ∧ 605 ∣ a * (2 * b + a) :=
  ⟨15, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (ho : Odd 606) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 606 ∧ 606 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 606 ∧ 606 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_607 (ho : Odd 607) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 607 ∧ 607 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 607 ∧ 607 ∣ a * (2 * b + a) :=
  absurd ⟨607, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_608 (ho : Odd 608) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 608 ∧ 608 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 608 ∧ 608 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_609 (ho : Odd 609) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 609 ∧ 609 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 609 ∧ 609 ∣ a * (2 * b + a) :=
  ⟨21, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (ho : Odd 610) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 610 ∧ 610 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 610 ∧ 610 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_611 (ho : Odd 611) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 611 ∧ 611 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 611 ∧ 611 ∣ a * (2 * b + a) :=
  ⟨39, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (ho : Odd 612) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 612 ∧ 612 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 612 ∧ 612 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_613 (ho : Odd 613) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 613 ∧ 613 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 613 ∧ 613 ∣ a * (2 * b + a) :=
  absurd ⟨613, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_614 (ho : Odd 614) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 614 ∧ 614 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 614 ∧ 614 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_615 (ho : Odd 615) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 615 ∧ 615 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 615 ∧ 615 ∣ a * (2 * b + a) :=
  ⟨15, 54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (ho : Odd 616) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 616 ∧ 616 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 616 ∧ 616 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_617 (ho : Odd 617) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 617 ∧ 617 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 617 ∧ 617 ∣ a * (2 * b + a) :=
  absurd ⟨617, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_618 (ho : Odd 618) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 618 ∧ 618 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 618 ∧ 618 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_619 (ho : Odd 619) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 619 ∧ 619 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 619 ∧ 619 ∣ a * (2 * b + a) :=
  absurd ⟨619, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_620 (ho : Odd 620) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 620 ∧ 620 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 620 ∧ 620 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_621 (ho : Odd 621) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 621 ∧ 621 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 621 ∧ 621 ∣ a * (2 * b + a) :=
  ⟨6, 204, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (ho : Odd 622) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 622 ∧ 622 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 622 ∧ 622 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_623 (ho : Odd 623) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 623 ∧ 623 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 623 ∧ 623 ∣ a * (2 * b + a) :=
  ⟨7, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (ho : Odd 624) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 624 ∧ 624 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 624 ∧ 624 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_625 (ho : Odd 625) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 625 ∧ 625 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 625 ∧ 625 ∣ a * (2 * b + a) :=
  ⟨25, 50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (ho : Odd 626) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 626 ∧ 626 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 626 ∧ 626 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_627 (ho : Odd 627) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 627 ∧ 627 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 627 ∧ 627 ∣ a * (2 * b + a) :=
  ⟨30, 194, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (ho : Odd 628) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 628 ∧ 628 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 628 ∧ 628 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_629 (ho : Odd 629) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 629 ∧ 629 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 629 ∧ 629 ∣ a * (2 * b + a) :=
  ⟨34, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (ho : Odd 630) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 630 ∧ 630 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 630 ∧ 630 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_631 (ho : Odd 631) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 631 ∧ 631 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 631 ∧ 631 ∣ a * (2 * b + a) :=
  absurd ⟨631, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_632 (ho : Odd 632) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 632 ∧ 632 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 632 ∧ 632 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_633 (ho : Odd 633) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 633 ∧ 633 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 633 ∧ 633 ∣ a * (2 * b + a) :=
  ⟨15, 98, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (ho : Odd 634) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 634 ∧ 634 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 634 ∧ 634 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_635 (ho : Odd 635) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 635 ∧ 635 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 635 ∧ 635 ∣ a * (2 * b + a) :=
  absurd ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_636 (ho : Odd 636) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 636 ∧ 636 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 636 ∧ 636 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_637 (ho : Odd 637) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 637 ∧ 637 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 637 ∧ 637 ∣ a * (2 * b + a) :=
  ⟨7, 224, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (ho : Odd 638) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 638 ∧ 638 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 638 ∧ 638 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_639 (ho : Odd 639) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 639 ∧ 639 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 639 ∧ 639 ∣ a * (2 * b + a) :=
  ⟨6, 210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (ho : Odd 640) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 640 ∧ 640 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 640 ∧ 640 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_641 (ho : Odd 641) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 641 ∧ 641 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 641 ∧ 641 ∣ a * (2 * b + a) :=
  absurd ⟨641, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_642 (ho : Odd 642) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 642 ∧ 642 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 642 ∧ 642 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_643 (ho : Odd 643) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 643 ∧ 643 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 643 ∧ 643 ∣ a * (2 * b + a) :=
  absurd ⟨643, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_644 (ho : Odd 644) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 644 ∧ 644 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 644 ∧ 644 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_645 (ho : Odd 645) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 645 ∧ 645 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 645 ∧ 645 ∣ a * (2 * b + a) :=
  ⟨12, 209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (ho : Odd 646) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 646 ∧ 646 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 646 ∧ 646 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_647 (ho : Odd 647) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 647 ∧ 647 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 647 ∧ 647 ∣ a * (2 * b + a) :=
  absurd ⟨647, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_648 (ho : Odd 648) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 648 ∧ 648 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 648 ∧ 648 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_649 (ho : Odd 649) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 649 ∧ 649 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 649 ∧ 649 ∣ a * (2 * b + a) :=
  ⟨22, 284, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (ho : Odd 650) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 650 ∧ 650 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 650 ∧ 650 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega

private theorem block_501_525 (m : ℕ) (hlo : 501 ≤ m) (hhi : m ≤ 525) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
private theorem block_526_550 (m : ℕ) (hlo : 526 ≤ m) (hhi : m ≤ 550) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
private theorem block_551_575 (m : ℕ) (hlo : 551 ≤ m) (hhi : m ≤ 575) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
private theorem block_576_600 (m : ℕ) (hlo : 576 ≤ m) (hhi : m ≤ 600) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
private theorem block_601_625 (m : ℕ) (hlo : 601 ≤ m) (hhi : m ≤ 625) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
private theorem block_626_650 (m : ℕ) (hlo : 626 ≤ m) (hhi : m ≤ 650) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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

private theorem of_range (m : ℕ) (hlo : 501 ≤ m) (hN : m ≤ 650) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  rcases Nat.lt_or_ge m 526 with h526 | h526
  · exact block_501_525 m hlo (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge m 551 with h551 | h551
  · exact block_526_550 m h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge m 576 with h576 | h576
  · exact block_551_575 m h551 (Nat.lt_succ_iff.mp h576) h0 h1
  rcases Nat.lt_or_ge m 601 with h601 | h601
  · exact block_576_600 m h576 (Nat.lt_succ_iff.mp h601) h0 h1
  rcases Nat.lt_or_ge m 626 with h626 | h626
  · exact block_601_625 m h601 (Nat.lt_succ_iff.mp h626) h0 h1
  exact block_626_650 m h626 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 500 < m → m ≤ 650 → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

def H2 : Prop := ∀ m : ℕ, 650 < m → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 501 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 650
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a387947_R3_H1_R1_H2_R1_H2_R1
