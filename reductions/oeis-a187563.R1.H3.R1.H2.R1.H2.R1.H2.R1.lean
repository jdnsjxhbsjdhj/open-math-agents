import OMAReductions.R_oeis_a187563_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a187563.R1.H3.R1.H2.R1.H2.R1 at p = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a187563_R1_H3_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 (hp : Nat.Prime 501) : ∃ q : ℕ, 501 < q ∧ q + 2 < 501 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ q : ℕ, 502 < q ∧ q + 2 < 502 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ q : ℕ, 503 < q ∧ q + 2 < 503 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ q : ℕ, 504 < q ∧ q + 2 < 504 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ q : ℕ, 505 < q ∧ q + 2 < 505 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ q : ℕ, 506 < q ∧ q + 2 < 506 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ q : ℕ, 507 < q ∧ q + 2 < 507 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ q : ℕ, 508 < q ∧ q + 2 < 508 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ q : ℕ, 509 < q ∧ q + 2 < 509 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ q : ℕ, 510 < q ∧ q + 2 < 510 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ q : ℕ, 511 < q ∧ q + 2 < 511 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ q : ℕ, 512 < q ∧ q + 2 < 512 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ q : ℕ, 513 < q ∧ q + 2 < 513 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ q : ℕ, 514 < q ∧ q + 2 < 514 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ q : ℕ, 515 < q ∧ q + 2 < 515 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ q : ℕ, 516 < q ∧ q + 2 < 516 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ q : ℕ, 517 < q ∧ q + 2 < 517 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ q : ℕ, 518 < q ∧ q + 2 < 518 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ q : ℕ, 519 < q ∧ q + 2 < 519 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ q : ℕ, 520 < q ∧ q + 2 < 520 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ q : ℕ, 521 < q ∧ q + 2 < 521 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ q : ℕ, 522 < q ∧ q + 2 < 522 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ q : ℕ, 523 < q ∧ q + 2 < 523 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ q : ℕ, 524 < q ∧ q + 2 < 524 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ q : ℕ, 525 < q ∧ q + 2 < 525 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ q : ℕ, 526 < q ∧ q + 2 < 526 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ q : ℕ, 527 < q ∧ q + 2 < 527 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ q : ℕ, 528 < q ∧ q + 2 < 528 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ q : ℕ, 529 < q ∧ q + 2 < 529 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ q : ℕ, 530 < q ∧ q + 2 < 530 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ q : ℕ, 531 < q ∧ q + 2 < 531 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ q : ℕ, 532 < q ∧ q + 2 < 532 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ q : ℕ, 533 < q ∧ q + 2 < 533 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ q : ℕ, 534 < q ∧ q + 2 < 534 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ q : ℕ, 535 < q ∧ q + 2 < 535 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ q : ℕ, 536 < q ∧ q + 2 < 536 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ q : ℕ, 537 < q ∧ q + 2 < 537 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ q : ℕ, 538 < q ∧ q + 2 < 538 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ q : ℕ, 539 < q ∧ q + 2 < 539 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ q : ℕ, 540 < q ∧ q + 2 < 540 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ q : ℕ, 541 < q ∧ q + 2 < 541 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ q : ℕ, 542 < q ∧ q + 2 < 542 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ q : ℕ, 543 < q ∧ q + 2 < 543 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ q : ℕ, 544 < q ∧ q + 2 < 544 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ q : ℕ, 545 < q ∧ q + 2 < 545 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ q : ℕ, 546 < q ∧ q + 2 < 546 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ q : ℕ, 547 < q ∧ q + 2 < 547 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ q : ℕ, 548 < q ∧ q + 2 < 548 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ q : ℕ, 549 < q ∧ q + 2 < 549 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ q : ℕ, 550 < q ∧ q + 2 < 550 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) : ∃ q : ℕ, 551 < q ∧ q + 2 < 551 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) : ∃ q : ℕ, 552 < q ∧ q + 2 < 552 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) : ∃ q : ℕ, 553 < q ∧ q + 2 < 553 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) : ∃ q : ℕ, 554 < q ∧ q + 2 < 554 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) : ∃ q : ℕ, 555 < q ∧ q + 2 < 555 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) : ∃ q : ℕ, 556 < q ∧ q + 2 < 556 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) : ∃ q : ℕ, 557 < q ∧ q + 2 < 557 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ q : ℕ, 558 < q ∧ q + 2 < 558 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) : ∃ q : ℕ, 559 < q ∧ q + 2 < 559 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) : ∃ q : ℕ, 560 < q ∧ q + 2 < 560 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) : ∃ q : ℕ, 561 < q ∧ q + 2 < 561 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) : ∃ q : ℕ, 562 < q ∧ q + 2 < 562 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) : ∃ q : ℕ, 563 < q ∧ q + 2 < 563 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ q : ℕ, 564 < q ∧ q + 2 < 564 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) : ∃ q : ℕ, 565 < q ∧ q + 2 < 565 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) : ∃ q : ℕ, 566 < q ∧ q + 2 < 566 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) : ∃ q : ℕ, 567 < q ∧ q + 2 < 567 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) : ∃ q : ℕ, 568 < q ∧ q + 2 < 568 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) : ∃ q : ℕ, 569 < q ∧ q + 2 < 569 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨599, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ q : ℕ, 570 < q ∧ q + 2 < 570 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) : ∃ q : ℕ, 571 < q ∧ q + 2 < 571 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨599, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ q : ℕ, 572 < q ∧ q + 2 < 572 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) : ∃ q : ℕ, 573 < q ∧ q + 2 < 573 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) : ∃ q : ℕ, 574 < q ∧ q + 2 < 574 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) : ∃ q : ℕ, 575 < q ∧ q + 2 < 575 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) : ∃ q : ℕ, 576 < q ∧ q + 2 < 576 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) : ∃ q : ℕ, 577 < q ∧ q + 2 < 577 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨599, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ q : ℕ, 578 < q ∧ q + 2 < 578 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) : ∃ q : ℕ, 579 < q ∧ q + 2 < 579 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) : ∃ q : ℕ, 580 < q ∧ q + 2 < 580 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) : ∃ q : ℕ, 581 < q ∧ q + 2 < 581 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) : ∃ q : ℕ, 582 < q ∧ q + 2 < 582 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) : ∃ q : ℕ, 583 < q ∧ q + 2 < 583 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) : ∃ q : ℕ, 584 < q ∧ q + 2 < 584 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) : ∃ q : ℕ, 585 < q ∧ q + 2 < 585 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) : ∃ q : ℕ, 586 < q ∧ q + 2 < 586 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) : ∃ q : ℕ, 587 < q ∧ q + 2 < 587 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨599, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ q : ℕ, 588 < q ∧ q + 2 < 588 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) : ∃ q : ℕ, 589 < q ∧ q + 2 < 589 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) : ∃ q : ℕ, 590 < q ∧ q + 2 < 590 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) : ∃ q : ℕ, 591 < q ∧ q + 2 < 591 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) : ∃ q : ℕ, 592 < q ∧ q + 2 < 592 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) : ∃ q : ℕ, 593 < q ∧ q + 2 < 593 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨599, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ q : ℕ, 594 < q ∧ q + 2 < 594 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) : ∃ q : ℕ, 595 < q ∧ q + 2 < 595 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) : ∃ q : ℕ, 596 < q ∧ q + 2 < 596 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) : ∃ q : ℕ, 597 < q ∧ q + 2 < 597 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) : ∃ q : ℕ, 598 < q ∧ q + 2 < 598 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) : ∃ q : ℕ, 599 < q ∧ q + 2 < 599 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨617, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ q : ℕ, 600 < q ∧ q + 2 < 600 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_601 (hp : Nat.Prime 601) : ∃ q : ℕ, 601 < q ∧ q + 2 < 601 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨617, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hp : Nat.Prime 602) : ∃ q : ℕ, 602 < q ∧ q + 2 < 602 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) : ∃ q : ℕ, 603 < q ∧ q + 2 < 603 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) : ∃ q : ℕ, 604 < q ∧ q + 2 < 604 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) : ∃ q : ℕ, 605 < q ∧ q + 2 < 605 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) : ∃ q : ℕ, 606 < q ∧ q + 2 < 606 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) : ∃ q : ℕ, 607 < q ∧ q + 2 < 607 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨617, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hp : Nat.Prime 608) : ∃ q : ℕ, 608 < q ∧ q + 2 < 608 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) : ∃ q : ℕ, 609 < q ∧ q + 2 < 609 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) : ∃ q : ℕ, 610 < q ∧ q + 2 < 610 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) : ∃ q : ℕ, 611 < q ∧ q + 2 < 611 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) : ∃ q : ℕ, 612 < q ∧ q + 2 < 612 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) : ∃ q : ℕ, 613 < q ∧ q + 2 < 613 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨617, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hp : Nat.Prime 614) : ∃ q : ℕ, 614 < q ∧ q + 2 < 614 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) : ∃ q : ℕ, 615 < q ∧ q + 2 < 615 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) : ∃ q : ℕ, 616 < q ∧ q + 2 < 616 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) : ∃ q : ℕ, 617 < q ∧ q + 2 < 617 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨641, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) : ∃ q : ℕ, 618 < q ∧ q + 2 < 618 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) : ∃ q : ℕ, 619 < q ∧ q + 2 < 619 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨641, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hp : Nat.Prime 620) : ∃ q : ℕ, 620 < q ∧ q + 2 < 620 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) : ∃ q : ℕ, 621 < q ∧ q + 2 < 621 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) : ∃ q : ℕ, 622 < q ∧ q + 2 < 622 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) : ∃ q : ℕ, 623 < q ∧ q + 2 < 623 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) : ∃ q : ℕ, 624 < q ∧ q + 2 < 624 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) : ∃ q : ℕ, 625 < q ∧ q + 2 < 625 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) : ∃ q : ℕ, 626 < q ∧ q + 2 < 626 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) : ∃ q : ℕ, 627 < q ∧ q + 2 < 627 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) : ∃ q : ℕ, 628 < q ∧ q + 2 < 628 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) : ∃ q : ℕ, 629 < q ∧ q + 2 < 629 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) : ∃ q : ℕ, 630 < q ∧ q + 2 < 630 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime 631) : ∃ q : ℕ, 631 < q ∧ q + 2 < 631 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨641, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hp : Nat.Prime 632) : ∃ q : ℕ, 632 < q ∧ q + 2 < 632 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) : ∃ q : ℕ, 633 < q ∧ q + 2 < 633 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) : ∃ q : ℕ, 634 < q ∧ q + 2 < 634 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) : ∃ q : ℕ, 635 < q ∧ q + 2 < 635 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) : ∃ q : ℕ, 636 < q ∧ q + 2 < 636 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) : ∃ q : ℕ, 637 < q ∧ q + 2 < 637 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) : ∃ q : ℕ, 638 < q ∧ q + 2 < 638 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) : ∃ q : ℕ, 639 < q ∧ q + 2 < 639 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) : ∃ q : ℕ, 640 < q ∧ q + 2 < 640 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime 641) : ∃ q : ℕ, 641 < q ∧ q + 2 < 641 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) : ∃ q : ℕ, 642 < q ∧ q + 2 < 642 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_643 (hp : Nat.Prime 643) : ∃ q : ℕ, 643 < q ∧ q + 2 < 643 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hp : Nat.Prime 644) : ∃ q : ℕ, 644 < q ∧ q + 2 < 644 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) : ∃ q : ℕ, 645 < q ∧ q + 2 < 645 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) : ∃ q : ℕ, 646 < q ∧ q + 2 < 646 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_647 (hp : Nat.Prime 647) : ∃ q : ℕ, 647 < q ∧ q + 2 < 647 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hp : Nat.Prime 648) : ∃ q : ℕ, 648 < q ∧ q + 2 < 648 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) : ∃ q : ℕ, 649 < q ∧ q + 2 < 649 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) : ∃ q : ℕ, 650 < q ∧ q + 2 < 650 ^ 2 ∧ q.Prime ∧ (q + 2).Prime :=
  by exact absurd hp (by norm_num)

private theorem block_501_525 (p : ℕ) (hlo : 501 ≤ p) (hhi : p ≤ 525) (h0 : p.Prime) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem block_526_550 (p : ℕ) (hlo : 526 ≤ p) (hhi : p ≤ 550) (h0 : p.Prime) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem block_551_575 (p : ℕ) (hlo : 551 ≤ p) (hhi : p ≤ 575) (h0 : p.Prime) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem block_576_600 (p : ℕ) (hlo : 576 ≤ p) (hhi : p ≤ 600) (h0 : p.Prime) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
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
private theorem block_601_625 (p : ℕ) (hlo : 601 ≤ p) (hhi : p ≤ 625) (h0 : p.Prime) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (p : ℕ) (hlo : 626 ≤ p) (hhi : p ≤ 650) (h0 : p.Prime) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  interval_cases p
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0

private theorem of_range (p : ℕ) (hlo : 501 ≤ p) (hN : p ≤ 650) (h0 : p.Prime) :
    ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime := by
  rcases Nat.lt_or_ge p 526 with h526 | h526
  · exact block_501_525 p hlo (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge p 551 with h551 | h551
  · exact block_526_550 p h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge p 576 with h576 | h576
  · exact block_551_575 p h551 (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge p 601 with h601 | h601
  · exact block_576_600 p h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge p 626 with h626 | h626
  · exact block_601_625 p h601 (Nat.lt_succ_iff.mp h626) h0
  exact block_626_650 p h626 hN h0

def H1 : Prop := ∀ p : ℕ, 500 < p → p ≤ 650 → p.Prime → ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime

def H2 : Prop := ∀ p : ℕ, 650 < p → p.Prime → ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime

theorem H1_holds : H1 := by
  intro p hlo hhi h0
  have hl : 501 ≤ p := by omega
  exact of_range p hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a187563_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0
  by_cases hle : p ≤ 650
  · exact h1 p hlo hle a0
  · exact h2 p (by omega) a0

end OMA.R_oeis_a187563_R1_H3_R1_H2_R1_H2_R1_H2_R1
