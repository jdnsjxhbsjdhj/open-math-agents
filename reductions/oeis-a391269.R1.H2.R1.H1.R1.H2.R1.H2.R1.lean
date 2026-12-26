import OMAReductions.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391269.R1.H2.R1.H1.R1.H2.R1 at p = 700 (cases in [551, 700]). -/

namespace OMA.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a391269

private lemma gpf_eq (m p : ℕ) (fs : List ℕ) (hprod : fs.prod = m)
    (hprimes : ∀ q ∈ fs, q.Prime) (hmem : p ∈ fs) (hle : ∀ q ∈ fs, q ≤ p) :
    gpf m = p := by
  have hm0 : m ≠ 0 := by
    rw [← hprod]; exact List.prod_ne_zero (fun h => (hprimes 0 h).ne_zero rfl)
  have hpf : m.primeFactors = fs.toFinset := by
    ext q
    simp only [Nat.mem_primeFactors, List.mem_toFinset, ne_eq, hm0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hq, hd⟩
      exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq) (fun b hb => Nat.prime_iff.mp (hprimes b hb)) (hprod ▸ hd)
    · intro hq
      exact ⟨hprimes q hq, hprod ▸ List.dvd_prod hq⟩
  unfold gpf
  rw [hpf]
  exact le_antisymm (Finset.sup_le fun q hq => hle q (List.mem_toFinset.mp hq))
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem))



private theorem exists_551 (hp1 : Nat.Prime 551) (hp2 : Nat.Prime (2 * 551 + 1)) (hp3 : Nat.Prime (4 * 551 + 3)) (hp4 : Nat.Prime (8 * 551 + 7)) : ∃ j : ℕ, g^[j] (8 * 551 + 7) ≤ 551 :=
  absurd hp1 (by norm_num)
private theorem exists_552 (hp1 : Nat.Prime 552) (hp2 : Nat.Prime (2 * 552 + 1)) (hp3 : Nat.Prime (4 * 552 + 3)) (hp4 : Nat.Prime (8 * 552 + 7)) : ∃ j : ℕ, g^[j] (8 * 552 + 7) ≤ 552 :=
  absurd hp1 (by norm_num)
private theorem exists_553 (hp1 : Nat.Prime 553) (hp2 : Nat.Prime (2 * 553 + 1)) (hp3 : Nat.Prime (4 * 553 + 3)) (hp4 : Nat.Prime (8 * 553 + 7)) : ∃ j : ℕ, g^[j] (8 * 553 + 7) ≤ 553 :=
  absurd hp1 (by norm_num)
private theorem exists_554 (hp1 : Nat.Prime 554) (hp2 : Nat.Prime (2 * 554 + 1)) (hp3 : Nat.Prime (4 * 554 + 3)) (hp4 : Nat.Prime (8 * 554 + 7)) : ∃ j : ℕ, g^[j] (8 * 554 + 7) ≤ 554 :=
  absurd hp1 (by norm_num)
private theorem exists_555 (hp1 : Nat.Prime 555) (hp2 : Nat.Prime (2 * 555 + 1)) (hp3 : Nat.Prime (4 * 555 + 3)) (hp4 : Nat.Prime (8 * 555 + 7)) : ∃ j : ℕ, g^[j] (8 * 555 + 7) ≤ 555 :=
  absurd hp1 (by norm_num)
private theorem exists_556 (hp1 : Nat.Prime 556) (hp2 : Nat.Prime (2 * 556 + 1)) (hp3 : Nat.Prime (4 * 556 + 3)) (hp4 : Nat.Prime (8 * 556 + 7)) : ∃ j : ℕ, g^[j] (8 * 556 + 7) ≤ 556 :=
  absurd hp1 (by norm_num)
private theorem exists_557 (hp1 : Nat.Prime 557) (hp2 : Nat.Prime (2 * 557 + 1)) (hp3 : Nat.Prime (4 * 557 + 3)) (hp4 : Nat.Prime (8 * 557 + 7)) : ∃ j : ℕ, g^[j] (8 * 557 + 7) ≤ 557 :=
  absurd hp2 (by norm_num)
private theorem exists_558 (hp1 : Nat.Prime 558) (hp2 : Nat.Prime (2 * 558 + 1)) (hp3 : Nat.Prime (4 * 558 + 3)) (hp4 : Nat.Prime (8 * 558 + 7)) : ∃ j : ℕ, g^[j] (8 * 558 + 7) ≤ 558 :=
  absurd hp1 (by norm_num)
private theorem exists_559 (hp1 : Nat.Prime 559) (hp2 : Nat.Prime (2 * 559 + 1)) (hp3 : Nat.Prime (4 * 559 + 3)) (hp4 : Nat.Prime (8 * 559 + 7)) : ∃ j : ℕ, g^[j] (8 * 559 + 7) ≤ 559 :=
  absurd hp1 (by norm_num)
private theorem exists_560 (hp1 : Nat.Prime 560) (hp2 : Nat.Prime (2 * 560 + 1)) (hp3 : Nat.Prime (4 * 560 + 3)) (hp4 : Nat.Prime (8 * 560 + 7)) : ∃ j : ℕ, g^[j] (8 * 560 + 7) ≤ 560 :=
  absurd hp1 (by norm_num)
private theorem exists_561 (hp1 : Nat.Prime 561) (hp2 : Nat.Prime (2 * 561 + 1)) (hp3 : Nat.Prime (4 * 561 + 3)) (hp4 : Nat.Prime (8 * 561 + 7)) : ∃ j : ℕ, g^[j] (8 * 561 + 7) ≤ 561 :=
  absurd hp1 (by norm_num)
private theorem exists_562 (hp1 : Nat.Prime 562) (hp2 : Nat.Prime (2 * 562 + 1)) (hp3 : Nat.Prime (4 * 562 + 3)) (hp4 : Nat.Prime (8 * 562 + 7)) : ∃ j : ℕ, g^[j] (8 * 562 + 7) ≤ 562 :=
  absurd hp1 (by norm_num)
private theorem exists_563 (hp1 : Nat.Prime 563) (hp2 : Nat.Prime (2 * 563 + 1)) (hp3 : Nat.Prime (4 * 563 + 3)) (hp4 : Nat.Prime (8 * 563 + 7)) : ∃ j : ℕ, g^[j] (8 * 563 + 7) ≤ 563 :=
  absurd hp2 (by norm_num)
private theorem exists_564 (hp1 : Nat.Prime 564) (hp2 : Nat.Prime (2 * 564 + 1)) (hp3 : Nat.Prime (4 * 564 + 3)) (hp4 : Nat.Prime (8 * 564 + 7)) : ∃ j : ℕ, g^[j] (8 * 564 + 7) ≤ 564 :=
  absurd hp1 (by norm_num)
private theorem exists_565 (hp1 : Nat.Prime 565) (hp2 : Nat.Prime (2 * 565 + 1)) (hp3 : Nat.Prime (4 * 565 + 3)) (hp4 : Nat.Prime (8 * 565 + 7)) : ∃ j : ℕ, g^[j] (8 * 565 + 7) ≤ 565 :=
  absurd hp1 (by norm_num)
private theorem exists_566 (hp1 : Nat.Prime 566) (hp2 : Nat.Prime (2 * 566 + 1)) (hp3 : Nat.Prime (4 * 566 + 3)) (hp4 : Nat.Prime (8 * 566 + 7)) : ∃ j : ℕ, g^[j] (8 * 566 + 7) ≤ 566 :=
  absurd hp1 (by norm_num)
private theorem exists_567 (hp1 : Nat.Prime 567) (hp2 : Nat.Prime (2 * 567 + 1)) (hp3 : Nat.Prime (4 * 567 + 3)) (hp4 : Nat.Prime (8 * 567 + 7)) : ∃ j : ℕ, g^[j] (8 * 567 + 7) ≤ 567 :=
  absurd hp1 (by norm_num)
private theorem exists_568 (hp1 : Nat.Prime 568) (hp2 : Nat.Prime (2 * 568 + 1)) (hp3 : Nat.Prime (4 * 568 + 3)) (hp4 : Nat.Prime (8 * 568 + 7)) : ∃ j : ℕ, g^[j] (8 * 568 + 7) ≤ 568 :=
  absurd hp1 (by norm_num)
private theorem exists_569 (hp1 : Nat.Prime 569) (hp2 : Nat.Prime (2 * 569 + 1)) (hp3 : Nat.Prime (4 * 569 + 3)) (hp4 : Nat.Prime (8 * 569 + 7)) : ∃ j : ℕ, g^[j] (8 * 569 + 7) ≤ 569 :=
  absurd hp2 (by norm_num)
private theorem exists_570 (hp1 : Nat.Prime 570) (hp2 : Nat.Prime (2 * 570 + 1)) (hp3 : Nat.Prime (4 * 570 + 3)) (hp4 : Nat.Prime (8 * 570 + 7)) : ∃ j : ℕ, g^[j] (8 * 570 + 7) ≤ 570 :=
  absurd hp1 (by norm_num)
private theorem exists_571 (hp1 : Nat.Prime 571) (hp2 : Nat.Prime (2 * 571 + 1)) (hp3 : Nat.Prime (4 * 571 + 3)) (hp4 : Nat.Prime (8 * 571 + 7)) : ∃ j : ℕ, g^[j] (8 * 571 + 7) ≤ 571 :=
  absurd hp2 (by norm_num)
private theorem exists_572 (hp1 : Nat.Prime 572) (hp2 : Nat.Prime (2 * 572 + 1)) (hp3 : Nat.Prime (4 * 572 + 3)) (hp4 : Nat.Prime (8 * 572 + 7)) : ∃ j : ℕ, g^[j] (8 * 572 + 7) ≤ 572 :=
  absurd hp1 (by norm_num)
private theorem exists_573 (hp1 : Nat.Prime 573) (hp2 : Nat.Prime (2 * 573 + 1)) (hp3 : Nat.Prime (4 * 573 + 3)) (hp4 : Nat.Prime (8 * 573 + 7)) : ∃ j : ℕ, g^[j] (8 * 573 + 7) ≤ 573 :=
  absurd hp1 (by norm_num)
private theorem exists_574 (hp1 : Nat.Prime 574) (hp2 : Nat.Prime (2 * 574 + 1)) (hp3 : Nat.Prime (4 * 574 + 3)) (hp4 : Nat.Prime (8 * 574 + 7)) : ∃ j : ℕ, g^[j] (8 * 574 + 7) ≤ 574 :=
  absurd hp1 (by norm_num)
private theorem exists_575 (hp1 : Nat.Prime 575) (hp2 : Nat.Prime (2 * 575 + 1)) (hp3 : Nat.Prime (4 * 575 + 3)) (hp4 : Nat.Prime (8 * 575 + 7)) : ∃ j : ℕ, g^[j] (8 * 575 + 7) ≤ 575 :=
  absurd hp1 (by norm_num)
private theorem exists_576 (hp1 : Nat.Prime 576) (hp2 : Nat.Prime (2 * 576 + 1)) (hp3 : Nat.Prime (4 * 576 + 3)) (hp4 : Nat.Prime (8 * 576 + 7)) : ∃ j : ℕ, g^[j] (8 * 576 + 7) ≤ 576 :=
  absurd hp1 (by norm_num)
private theorem exists_577 (hp1 : Nat.Prime 577) (hp2 : Nat.Prime (2 * 577 + 1)) (hp3 : Nat.Prime (4 * 577 + 3)) (hp4 : Nat.Prime (8 * 577 + 7)) : ∃ j : ℕ, g^[j] (8 * 577 + 7) ≤ 577 :=
  absurd hp2 (by norm_num)
private theorem exists_578 (hp1 : Nat.Prime 578) (hp2 : Nat.Prime (2 * 578 + 1)) (hp3 : Nat.Prime (4 * 578 + 3)) (hp4 : Nat.Prime (8 * 578 + 7)) : ∃ j : ℕ, g^[j] (8 * 578 + 7) ≤ 578 :=
  absurd hp1 (by norm_num)
private theorem exists_579 (hp1 : Nat.Prime 579) (hp2 : Nat.Prime (2 * 579 + 1)) (hp3 : Nat.Prime (4 * 579 + 3)) (hp4 : Nat.Prime (8 * 579 + 7)) : ∃ j : ℕ, g^[j] (8 * 579 + 7) ≤ 579 :=
  absurd hp1 (by norm_num)
private theorem exists_580 (hp1 : Nat.Prime 580) (hp2 : Nat.Prime (2 * 580 + 1)) (hp3 : Nat.Prime (4 * 580 + 3)) (hp4 : Nat.Prime (8 * 580 + 7)) : ∃ j : ℕ, g^[j] (8 * 580 + 7) ≤ 580 :=
  absurd hp1 (by norm_num)
private theorem exists_581 (hp1 : Nat.Prime 581) (hp2 : Nat.Prime (2 * 581 + 1)) (hp3 : Nat.Prime (4 * 581 + 3)) (hp4 : Nat.Prime (8 * 581 + 7)) : ∃ j : ℕ, g^[j] (8 * 581 + 7) ≤ 581 :=
  absurd hp1 (by norm_num)
private theorem exists_582 (hp1 : Nat.Prime 582) (hp2 : Nat.Prime (2 * 582 + 1)) (hp3 : Nat.Prime (4 * 582 + 3)) (hp4 : Nat.Prime (8 * 582 + 7)) : ∃ j : ℕ, g^[j] (8 * 582 + 7) ≤ 582 :=
  absurd hp1 (by norm_num)
private theorem exists_583 (hp1 : Nat.Prime 583) (hp2 : Nat.Prime (2 * 583 + 1)) (hp3 : Nat.Prime (4 * 583 + 3)) (hp4 : Nat.Prime (8 * 583 + 7)) : ∃ j : ℕ, g^[j] (8 * 583 + 7) ≤ 583 :=
  absurd hp1 (by norm_num)
private theorem exists_584 (hp1 : Nat.Prime 584) (hp2 : Nat.Prime (2 * 584 + 1)) (hp3 : Nat.Prime (4 * 584 + 3)) (hp4 : Nat.Prime (8 * 584 + 7)) : ∃ j : ℕ, g^[j] (8 * 584 + 7) ≤ 584 :=
  absurd hp1 (by norm_num)
private theorem exists_585 (hp1 : Nat.Prime 585) (hp2 : Nat.Prime (2 * 585 + 1)) (hp3 : Nat.Prime (4 * 585 + 3)) (hp4 : Nat.Prime (8 * 585 + 7)) : ∃ j : ℕ, g^[j] (8 * 585 + 7) ≤ 585 :=
  absurd hp1 (by norm_num)
private theorem exists_586 (hp1 : Nat.Prime 586) (hp2 : Nat.Prime (2 * 586 + 1)) (hp3 : Nat.Prime (4 * 586 + 3)) (hp4 : Nat.Prime (8 * 586 + 7)) : ∃ j : ℕ, g^[j] (8 * 586 + 7) ≤ 586 :=
  absurd hp1 (by norm_num)
private theorem exists_587 (hp1 : Nat.Prime 587) (hp2 : Nat.Prime (2 * 587 + 1)) (hp3 : Nat.Prime (4 * 587 + 3)) (hp4 : Nat.Prime (8 * 587 + 7)) : ∃ j : ℕ, g^[j] (8 * 587 + 7) ≤ 587 :=
  absurd hp2 (by norm_num)
private theorem exists_588 (hp1 : Nat.Prime 588) (hp2 : Nat.Prime (2 * 588 + 1)) (hp3 : Nat.Prime (4 * 588 + 3)) (hp4 : Nat.Prime (8 * 588 + 7)) : ∃ j : ℕ, g^[j] (8 * 588 + 7) ≤ 588 :=
  absurd hp1 (by norm_num)
private theorem exists_589 (hp1 : Nat.Prime 589) (hp2 : Nat.Prime (2 * 589 + 1)) (hp3 : Nat.Prime (4 * 589 + 3)) (hp4 : Nat.Prime (8 * 589 + 7)) : ∃ j : ℕ, g^[j] (8 * 589 + 7) ≤ 589 :=
  absurd hp1 (by norm_num)
private theorem exists_590 (hp1 : Nat.Prime 590) (hp2 : Nat.Prime (2 * 590 + 1)) (hp3 : Nat.Prime (4 * 590 + 3)) (hp4 : Nat.Prime (8 * 590 + 7)) : ∃ j : ℕ, g^[j] (8 * 590 + 7) ≤ 590 :=
  absurd hp1 (by norm_num)
private theorem exists_591 (hp1 : Nat.Prime 591) (hp2 : Nat.Prime (2 * 591 + 1)) (hp3 : Nat.Prime (4 * 591 + 3)) (hp4 : Nat.Prime (8 * 591 + 7)) : ∃ j : ℕ, g^[j] (8 * 591 + 7) ≤ 591 :=
  absurd hp1 (by norm_num)
private theorem exists_592 (hp1 : Nat.Prime 592) (hp2 : Nat.Prime (2 * 592 + 1)) (hp3 : Nat.Prime (4 * 592 + 3)) (hp4 : Nat.Prime (8 * 592 + 7)) : ∃ j : ℕ, g^[j] (8 * 592 + 7) ≤ 592 :=
  absurd hp1 (by norm_num)
private theorem exists_593 (hp1 : Nat.Prime 593) (hp2 : Nat.Prime (2 * 593 + 1)) (hp3 : Nat.Prime (4 * 593 + 3)) (hp4 : Nat.Prime (8 * 593 + 7)) : ∃ j : ℕ, g^[j] (8 * 593 + 7) ≤ 593 :=
  absurd hp3 (by norm_num)
private theorem exists_594 (hp1 : Nat.Prime 594) (hp2 : Nat.Prime (2 * 594 + 1)) (hp3 : Nat.Prime (4 * 594 + 3)) (hp4 : Nat.Prime (8 * 594 + 7)) : ∃ j : ℕ, g^[j] (8 * 594 + 7) ≤ 594 :=
  absurd hp1 (by norm_num)
private theorem exists_595 (hp1 : Nat.Prime 595) (hp2 : Nat.Prime (2 * 595 + 1)) (hp3 : Nat.Prime (4 * 595 + 3)) (hp4 : Nat.Prime (8 * 595 + 7)) : ∃ j : ℕ, g^[j] (8 * 595 + 7) ≤ 595 :=
  absurd hp1 (by norm_num)
private theorem exists_596 (hp1 : Nat.Prime 596) (hp2 : Nat.Prime (2 * 596 + 1)) (hp3 : Nat.Prime (4 * 596 + 3)) (hp4 : Nat.Prime (8 * 596 + 7)) : ∃ j : ℕ, g^[j] (8 * 596 + 7) ≤ 596 :=
  absurd hp1 (by norm_num)
private theorem exists_597 (hp1 : Nat.Prime 597) (hp2 : Nat.Prime (2 * 597 + 1)) (hp3 : Nat.Prime (4 * 597 + 3)) (hp4 : Nat.Prime (8 * 597 + 7)) : ∃ j : ℕ, g^[j] (8 * 597 + 7) ≤ 597 :=
  absurd hp1 (by norm_num)
private theorem exists_598 (hp1 : Nat.Prime 598) (hp2 : Nat.Prime (2 * 598 + 1)) (hp3 : Nat.Prime (4 * 598 + 3)) (hp4 : Nat.Prime (8 * 598 + 7)) : ∃ j : ℕ, g^[j] (8 * 598 + 7) ≤ 598 :=
  absurd hp1 (by norm_num)
private theorem exists_599 (hp1 : Nat.Prime 599) (hp2 : Nat.Prime (2 * 599 + 1)) (hp3 : Nat.Prime (4 * 599 + 3)) (hp4 : Nat.Prime (8 * 599 + 7)) : ∃ j : ℕ, g^[j] (8 * 599 + 7) ≤ 599 :=
  absurd hp2 (by norm_num)
private theorem exists_600 (hp1 : Nat.Prime 600) (hp2 : Nat.Prime (2 * 600 + 1)) (hp3 : Nat.Prime (4 * 600 + 3)) (hp4 : Nat.Prime (8 * 600 + 7)) : ∃ j : ℕ, g^[j] (8 * 600 + 7) ≤ 600 :=
  absurd hp1 (by norm_num)
private theorem exists_601 (hp1 : Nat.Prime 601) (hp2 : Nat.Prime (2 * 601 + 1)) (hp3 : Nat.Prime (4 * 601 + 3)) (hp4 : Nat.Prime (8 * 601 + 7)) : ∃ j : ℕ, g^[j] (8 * 601 + 7) ≤ 601 :=
  absurd hp2 (by norm_num)
private theorem exists_602 (hp1 : Nat.Prime 602) (hp2 : Nat.Prime (2 * 602 + 1)) (hp3 : Nat.Prime (4 * 602 + 3)) (hp4 : Nat.Prime (8 * 602 + 7)) : ∃ j : ℕ, g^[j] (8 * 602 + 7) ≤ 602 :=
  absurd hp1 (by norm_num)
private theorem exists_603 (hp1 : Nat.Prime 603) (hp2 : Nat.Prime (2 * 603 + 1)) (hp3 : Nat.Prime (4 * 603 + 3)) (hp4 : Nat.Prime (8 * 603 + 7)) : ∃ j : ℕ, g^[j] (8 * 603 + 7) ≤ 603 :=
  absurd hp1 (by norm_num)
private theorem exists_604 (hp1 : Nat.Prime 604) (hp2 : Nat.Prime (2 * 604 + 1)) (hp3 : Nat.Prime (4 * 604 + 3)) (hp4 : Nat.Prime (8 * 604 + 7)) : ∃ j : ℕ, g^[j] (8 * 604 + 7) ≤ 604 :=
  absurd hp1 (by norm_num)
private theorem exists_605 (hp1 : Nat.Prime 605) (hp2 : Nat.Prime (2 * 605 + 1)) (hp3 : Nat.Prime (4 * 605 + 3)) (hp4 : Nat.Prime (8 * 605 + 7)) : ∃ j : ℕ, g^[j] (8 * 605 + 7) ≤ 605 :=
  absurd hp1 (by norm_num)
private theorem exists_606 (hp1 : Nat.Prime 606) (hp2 : Nat.Prime (2 * 606 + 1)) (hp3 : Nat.Prime (4 * 606 + 3)) (hp4 : Nat.Prime (8 * 606 + 7)) : ∃ j : ℕ, g^[j] (8 * 606 + 7) ≤ 606 :=
  absurd hp1 (by norm_num)
private theorem exists_607 (hp1 : Nat.Prime 607) (hp2 : Nat.Prime (2 * 607 + 1)) (hp3 : Nat.Prime (4 * 607 + 3)) (hp4 : Nat.Prime (8 * 607 + 7)) : ∃ j : ℕ, g^[j] (8 * 607 + 7) ≤ 607 :=
  absurd hp2 (by norm_num)
private theorem exists_608 (hp1 : Nat.Prime 608) (hp2 : Nat.Prime (2 * 608 + 1)) (hp3 : Nat.Prime (4 * 608 + 3)) (hp4 : Nat.Prime (8 * 608 + 7)) : ∃ j : ℕ, g^[j] (8 * 608 + 7) ≤ 608 :=
  absurd hp1 (by norm_num)
private theorem exists_609 (hp1 : Nat.Prime 609) (hp2 : Nat.Prime (2 * 609 + 1)) (hp3 : Nat.Prime (4 * 609 + 3)) (hp4 : Nat.Prime (8 * 609 + 7)) : ∃ j : ℕ, g^[j] (8 * 609 + 7) ≤ 609 :=
  absurd hp1 (by norm_num)
private theorem exists_610 (hp1 : Nat.Prime 610) (hp2 : Nat.Prime (2 * 610 + 1)) (hp3 : Nat.Prime (4 * 610 + 3)) (hp4 : Nat.Prime (8 * 610 + 7)) : ∃ j : ℕ, g^[j] (8 * 610 + 7) ≤ 610 :=
  absurd hp1 (by norm_num)
private theorem exists_611 (hp1 : Nat.Prime 611) (hp2 : Nat.Prime (2 * 611 + 1)) (hp3 : Nat.Prime (4 * 611 + 3)) (hp4 : Nat.Prime (8 * 611 + 7)) : ∃ j : ℕ, g^[j] (8 * 611 + 7) ≤ 611 :=
  absurd hp1 (by norm_num)
private theorem exists_612 (hp1 : Nat.Prime 612) (hp2 : Nat.Prime (2 * 612 + 1)) (hp3 : Nat.Prime (4 * 612 + 3)) (hp4 : Nat.Prime (8 * 612 + 7)) : ∃ j : ℕ, g^[j] (8 * 612 + 7) ≤ 612 :=
  absurd hp1 (by norm_num)
private theorem exists_613 (hp1 : Nat.Prime 613) (hp2 : Nat.Prime (2 * 613 + 1)) (hp3 : Nat.Prime (4 * 613 + 3)) (hp4 : Nat.Prime (8 * 613 + 7)) : ∃ j : ℕ, g^[j] (8 * 613 + 7) ≤ 613 :=
  absurd hp2 (by norm_num)
private theorem exists_614 (hp1 : Nat.Prime 614) (hp2 : Nat.Prime (2 * 614 + 1)) (hp3 : Nat.Prime (4 * 614 + 3)) (hp4 : Nat.Prime (8 * 614 + 7)) : ∃ j : ℕ, g^[j] (8 * 614 + 7) ≤ 614 :=
  absurd hp1 (by norm_num)
private theorem exists_615 (hp1 : Nat.Prime 615) (hp2 : Nat.Prime (2 * 615 + 1)) (hp3 : Nat.Prime (4 * 615 + 3)) (hp4 : Nat.Prime (8 * 615 + 7)) : ∃ j : ℕ, g^[j] (8 * 615 + 7) ≤ 615 :=
  absurd hp1 (by norm_num)
private theorem exists_616 (hp1 : Nat.Prime 616) (hp2 : Nat.Prime (2 * 616 + 1)) (hp3 : Nat.Prime (4 * 616 + 3)) (hp4 : Nat.Prime (8 * 616 + 7)) : ∃ j : ℕ, g^[j] (8 * 616 + 7) ≤ 616 :=
  absurd hp1 (by norm_num)
private theorem exists_617 (hp1 : Nat.Prime 617) (hp2 : Nat.Prime (2 * 617 + 1)) (hp3 : Nat.Prime (4 * 617 + 3)) (hp4 : Nat.Prime (8 * 617 + 7)) : ∃ j : ℕ, g^[j] (8 * 617 + 7) ≤ 617 :=
  absurd hp2 (by norm_num)
private theorem exists_618 (hp1 : Nat.Prime 618) (hp2 : Nat.Prime (2 * 618 + 1)) (hp3 : Nat.Prime (4 * 618 + 3)) (hp4 : Nat.Prime (8 * 618 + 7)) : ∃ j : ℕ, g^[j] (8 * 618 + 7) ≤ 618 :=
  absurd hp1 (by norm_num)
private theorem exists_619 (hp1 : Nat.Prime 619) (hp2 : Nat.Prime (2 * 619 + 1)) (hp3 : Nat.Prime (4 * 619 + 3)) (hp4 : Nat.Prime (8 * 619 + 7)) : ∃ j : ℕ, g^[j] (8 * 619 + 7) ≤ 619 :=
  absurd hp2 (by norm_num)
private theorem exists_620 (hp1 : Nat.Prime 620) (hp2 : Nat.Prime (2 * 620 + 1)) (hp3 : Nat.Prime (4 * 620 + 3)) (hp4 : Nat.Prime (8 * 620 + 7)) : ∃ j : ℕ, g^[j] (8 * 620 + 7) ≤ 620 :=
  absurd hp1 (by norm_num)
private theorem exists_621 (hp1 : Nat.Prime 621) (hp2 : Nat.Prime (2 * 621 + 1)) (hp3 : Nat.Prime (4 * 621 + 3)) (hp4 : Nat.Prime (8 * 621 + 7)) : ∃ j : ℕ, g^[j] (8 * 621 + 7) ≤ 621 :=
  absurd hp1 (by norm_num)
private theorem exists_622 (hp1 : Nat.Prime 622) (hp2 : Nat.Prime (2 * 622 + 1)) (hp3 : Nat.Prime (4 * 622 + 3)) (hp4 : Nat.Prime (8 * 622 + 7)) : ∃ j : ℕ, g^[j] (8 * 622 + 7) ≤ 622 :=
  absurd hp1 (by norm_num)
private theorem exists_623 (hp1 : Nat.Prime 623) (hp2 : Nat.Prime (2 * 623 + 1)) (hp3 : Nat.Prime (4 * 623 + 3)) (hp4 : Nat.Prime (8 * 623 + 7)) : ∃ j : ℕ, g^[j] (8 * 623 + 7) ≤ 623 :=
  absurd hp1 (by norm_num)
private theorem exists_624 (hp1 : Nat.Prime 624) (hp2 : Nat.Prime (2 * 624 + 1)) (hp3 : Nat.Prime (4 * 624 + 3)) (hp4 : Nat.Prime (8 * 624 + 7)) : ∃ j : ℕ, g^[j] (8 * 624 + 7) ≤ 624 :=
  absurd hp1 (by norm_num)
private theorem exists_625 (hp1 : Nat.Prime 625) (hp2 : Nat.Prime (2 * 625 + 1)) (hp3 : Nat.Prime (4 * 625 + 3)) (hp4 : Nat.Prime (8 * 625 + 7)) : ∃ j : ℕ, g^[j] (8 * 625 + 7) ≤ 625 :=
  absurd hp1 (by norm_num)
private theorem exists_626 (hp1 : Nat.Prime 626) (hp2 : Nat.Prime (2 * 626 + 1)) (hp3 : Nat.Prime (4 * 626 + 3)) (hp4 : Nat.Prime (8 * 626 + 7)) : ∃ j : ℕ, g^[j] (8 * 626 + 7) ≤ 626 :=
  absurd hp1 (by norm_num)
private theorem exists_627 (hp1 : Nat.Prime 627) (hp2 : Nat.Prime (2 * 627 + 1)) (hp3 : Nat.Prime (4 * 627 + 3)) (hp4 : Nat.Prime (8 * 627 + 7)) : ∃ j : ℕ, g^[j] (8 * 627 + 7) ≤ 627 :=
  absurd hp1 (by norm_num)
private theorem exists_628 (hp1 : Nat.Prime 628) (hp2 : Nat.Prime (2 * 628 + 1)) (hp3 : Nat.Prime (4 * 628 + 3)) (hp4 : Nat.Prime (8 * 628 + 7)) : ∃ j : ℕ, g^[j] (8 * 628 + 7) ≤ 628 :=
  absurd hp1 (by norm_num)
private theorem exists_629 (hp1 : Nat.Prime 629) (hp2 : Nat.Prime (2 * 629 + 1)) (hp3 : Nat.Prime (4 * 629 + 3)) (hp4 : Nat.Prime (8 * 629 + 7)) : ∃ j : ℕ, g^[j] (8 * 629 + 7) ≤ 629 :=
  absurd hp1 (by norm_num)
private theorem exists_630 (hp1 : Nat.Prime 630) (hp2 : Nat.Prime (2 * 630 + 1)) (hp3 : Nat.Prime (4 * 630 + 3)) (hp4 : Nat.Prime (8 * 630 + 7)) : ∃ j : ℕ, g^[j] (8 * 630 + 7) ≤ 630 :=
  absurd hp1 (by norm_num)
private theorem exists_631 (hp1 : Nat.Prime 631) (hp2 : Nat.Prime (2 * 631 + 1)) (hp3 : Nat.Prime (4 * 631 + 3)) (hp4 : Nat.Prime (8 * 631 + 7)) : ∃ j : ℕ, g^[j] (8 * 631 + 7) ≤ 631 :=
  absurd hp2 (by norm_num)
private theorem exists_632 (hp1 : Nat.Prime 632) (hp2 : Nat.Prime (2 * 632 + 1)) (hp3 : Nat.Prime (4 * 632 + 3)) (hp4 : Nat.Prime (8 * 632 + 7)) : ∃ j : ℕ, g^[j] (8 * 632 + 7) ≤ 632 :=
  absurd hp1 (by norm_num)
private theorem exists_633 (hp1 : Nat.Prime 633) (hp2 : Nat.Prime (2 * 633 + 1)) (hp3 : Nat.Prime (4 * 633 + 3)) (hp4 : Nat.Prime (8 * 633 + 7)) : ∃ j : ℕ, g^[j] (8 * 633 + 7) ≤ 633 :=
  absurd hp1 (by norm_num)
private theorem exists_634 (hp1 : Nat.Prime 634) (hp2 : Nat.Prime (2 * 634 + 1)) (hp3 : Nat.Prime (4 * 634 + 3)) (hp4 : Nat.Prime (8 * 634 + 7)) : ∃ j : ℕ, g^[j] (8 * 634 + 7) ≤ 634 :=
  absurd hp1 (by norm_num)
private theorem exists_635 (hp1 : Nat.Prime 635) (hp2 : Nat.Prime (2 * 635 + 1)) (hp3 : Nat.Prime (4 * 635 + 3)) (hp4 : Nat.Prime (8 * 635 + 7)) : ∃ j : ℕ, g^[j] (8 * 635 + 7) ≤ 635 :=
  absurd hp1 (by norm_num)
private theorem exists_636 (hp1 : Nat.Prime 636) (hp2 : Nat.Prime (2 * 636 + 1)) (hp3 : Nat.Prime (4 * 636 + 3)) (hp4 : Nat.Prime (8 * 636 + 7)) : ∃ j : ℕ, g^[j] (8 * 636 + 7) ≤ 636 :=
  absurd hp1 (by norm_num)
private theorem exists_637 (hp1 : Nat.Prime 637) (hp2 : Nat.Prime (2 * 637 + 1)) (hp3 : Nat.Prime (4 * 637 + 3)) (hp4 : Nat.Prime (8 * 637 + 7)) : ∃ j : ℕ, g^[j] (8 * 637 + 7) ≤ 637 :=
  absurd hp1 (by norm_num)
private theorem exists_638 (hp1 : Nat.Prime 638) (hp2 : Nat.Prime (2 * 638 + 1)) (hp3 : Nat.Prime (4 * 638 + 3)) (hp4 : Nat.Prime (8 * 638 + 7)) : ∃ j : ℕ, g^[j] (8 * 638 + 7) ≤ 638 :=
  absurd hp1 (by norm_num)
private theorem exists_639 (hp1 : Nat.Prime 639) (hp2 : Nat.Prime (2 * 639 + 1)) (hp3 : Nat.Prime (4 * 639 + 3)) (hp4 : Nat.Prime (8 * 639 + 7)) : ∃ j : ℕ, g^[j] (8 * 639 + 7) ≤ 639 :=
  absurd hp1 (by norm_num)
private theorem exists_640 (hp1 : Nat.Prime 640) (hp2 : Nat.Prime (2 * 640 + 1)) (hp3 : Nat.Prime (4 * 640 + 3)) (hp4 : Nat.Prime (8 * 640 + 7)) : ∃ j : ℕ, g^[j] (8 * 640 + 7) ≤ 640 :=
  absurd hp1 (by norm_num)
private theorem exists_641 (hp1 : Nat.Prime 641) (hp2 : Nat.Prime (2 * 641 + 1)) (hp3 : Nat.Prime (4 * 641 + 3)) (hp4 : Nat.Prime (8 * 641 + 7)) : ∃ j : ℕ, g^[j] (8 * 641 + 7) ≤ 641 :=
  absurd hp3 (by norm_num)
private theorem exists_642 (hp1 : Nat.Prime 642) (hp2 : Nat.Prime (2 * 642 + 1)) (hp3 : Nat.Prime (4 * 642 + 3)) (hp4 : Nat.Prime (8 * 642 + 7)) : ∃ j : ℕ, g^[j] (8 * 642 + 7) ≤ 642 :=
  absurd hp1 (by norm_num)
private theorem exists_643 (hp1 : Nat.Prime 643) (hp2 : Nat.Prime (2 * 643 + 1)) (hp3 : Nat.Prime (4 * 643 + 3)) (hp4 : Nat.Prime (8 * 643 + 7)) : ∃ j : ℕ, g^[j] (8 * 643 + 7) ≤ 643 :=
  absurd hp2 (by norm_num)
private theorem exists_644 (hp1 : Nat.Prime 644) (hp2 : Nat.Prime (2 * 644 + 1)) (hp3 : Nat.Prime (4 * 644 + 3)) (hp4 : Nat.Prime (8 * 644 + 7)) : ∃ j : ℕ, g^[j] (8 * 644 + 7) ≤ 644 :=
  absurd hp1 (by norm_num)
private theorem exists_645 (hp1 : Nat.Prime 645) (hp2 : Nat.Prime (2 * 645 + 1)) (hp3 : Nat.Prime (4 * 645 + 3)) (hp4 : Nat.Prime (8 * 645 + 7)) : ∃ j : ℕ, g^[j] (8 * 645 + 7) ≤ 645 :=
  absurd hp1 (by norm_num)
private theorem exists_646 (hp1 : Nat.Prime 646) (hp2 : Nat.Prime (2 * 646 + 1)) (hp3 : Nat.Prime (4 * 646 + 3)) (hp4 : Nat.Prime (8 * 646 + 7)) : ∃ j : ℕ, g^[j] (8 * 646 + 7) ≤ 646 :=
  absurd hp1 (by norm_num)
private theorem exists_647 (hp1 : Nat.Prime 647) (hp2 : Nat.Prime (2 * 647 + 1)) (hp3 : Nat.Prime (4 * 647 + 3)) (hp4 : Nat.Prime (8 * 647 + 7)) : ∃ j : ℕ, g^[j] (8 * 647 + 7) ≤ 647 :=
  absurd hp2 (by norm_num)
private theorem exists_648 (hp1 : Nat.Prime 648) (hp2 : Nat.Prime (2 * 648 + 1)) (hp3 : Nat.Prime (4 * 648 + 3)) (hp4 : Nat.Prime (8 * 648 + 7)) : ∃ j : ℕ, g^[j] (8 * 648 + 7) ≤ 648 :=
  absurd hp1 (by norm_num)
private theorem exists_649 (hp1 : Nat.Prime 649) (hp2 : Nat.Prime (2 * 649 + 1)) (hp3 : Nat.Prime (4 * 649 + 3)) (hp4 : Nat.Prime (8 * 649 + 7)) : ∃ j : ℕ, g^[j] (8 * 649 + 7) ≤ 649 :=
  absurd hp1 (by norm_num)
private theorem exists_650 (hp1 : Nat.Prime 650) (hp2 : Nat.Prime (2 * 650 + 1)) (hp3 : Nat.Prime (4 * 650 + 3)) (hp4 : Nat.Prime (8 * 650 + 7)) : ∃ j : ℕ, g^[j] (8 * 650 + 7) ≤ 650 :=
  absurd hp1 (by norm_num)
private theorem exists_651 (hp1 : Nat.Prime 651) (hp2 : Nat.Prime (2 * 651 + 1)) (hp3 : Nat.Prime (4 * 651 + 3)) (hp4 : Nat.Prime (8 * 651 + 7)) : ∃ j : ℕ, g^[j] (8 * 651 + 7) ≤ 651 :=
  absurd hp1 (by norm_num)
private theorem exists_652 (hp1 : Nat.Prime 652) (hp2 : Nat.Prime (2 * 652 + 1)) (hp3 : Nat.Prime (4 * 652 + 3)) (hp4 : Nat.Prime (8 * 652 + 7)) : ∃ j : ℕ, g^[j] (8 * 652 + 7) ≤ 652 :=
  absurd hp1 (by norm_num)
private theorem exists_653 (hp1 : Nat.Prime 653) (hp2 : Nat.Prime (2 * 653 + 1)) (hp3 : Nat.Prime (4 * 653 + 3)) (hp4 : Nat.Prime (8 * 653 + 7)) : ∃ j : ℕ, g^[j] (8 * 653 + 7) ≤ 653 :=
  absurd hp3 (by norm_num)
private theorem exists_654 (hp1 : Nat.Prime 654) (hp2 : Nat.Prime (2 * 654 + 1)) (hp3 : Nat.Prime (4 * 654 + 3)) (hp4 : Nat.Prime (8 * 654 + 7)) : ∃ j : ℕ, g^[j] (8 * 654 + 7) ≤ 654 :=
  absurd hp1 (by norm_num)
private theorem exists_655 (hp1 : Nat.Prime 655) (hp2 : Nat.Prime (2 * 655 + 1)) (hp3 : Nat.Prime (4 * 655 + 3)) (hp4 : Nat.Prime (8 * 655 + 7)) : ∃ j : ℕ, g^[j] (8 * 655 + 7) ≤ 655 :=
  absurd hp1 (by norm_num)
private theorem exists_656 (hp1 : Nat.Prime 656) (hp2 : Nat.Prime (2 * 656 + 1)) (hp3 : Nat.Prime (4 * 656 + 3)) (hp4 : Nat.Prime (8 * 656 + 7)) : ∃ j : ℕ, g^[j] (8 * 656 + 7) ≤ 656 :=
  absurd hp1 (by norm_num)
private theorem exists_657 (hp1 : Nat.Prime 657) (hp2 : Nat.Prime (2 * 657 + 1)) (hp3 : Nat.Prime (4 * 657 + 3)) (hp4 : Nat.Prime (8 * 657 + 7)) : ∃ j : ℕ, g^[j] (8 * 657 + 7) ≤ 657 :=
  absurd hp1 (by norm_num)
private theorem exists_658 (hp1 : Nat.Prime 658) (hp2 : Nat.Prime (2 * 658 + 1)) (hp3 : Nat.Prime (4 * 658 + 3)) (hp4 : Nat.Prime (8 * 658 + 7)) : ∃ j : ℕ, g^[j] (8 * 658 + 7) ≤ 658 :=
  absurd hp1 (by norm_num)
private theorem exists_659 (hp1 : Nat.Prime 659) (hp2 : Nat.Prime (2 * 659 + 1)) (hp3 : Nat.Prime (4 * 659 + 3)) (hp4 : Nat.Prime (8 * 659 + 7)) : ∃ j : ℕ, g^[j] (8 * 659 + 7) ≤ 659 :=
  absurd hp3 (by norm_num)
private theorem exists_660 (hp1 : Nat.Prime 660) (hp2 : Nat.Prime (2 * 660 + 1)) (hp3 : Nat.Prime (4 * 660 + 3)) (hp4 : Nat.Prime (8 * 660 + 7)) : ∃ j : ℕ, g^[j] (8 * 660 + 7) ≤ 660 :=
  absurd hp1 (by norm_num)
private theorem exists_661 (hp1 : Nat.Prime 661) (hp2 : Nat.Prime (2 * 661 + 1)) (hp3 : Nat.Prime (4 * 661 + 3)) (hp4 : Nat.Prime (8 * 661 + 7)) : ∃ j : ℕ, g^[j] (8 * 661 + 7) ≤ 661 :=
  absurd hp2 (by norm_num)
private theorem exists_662 (hp1 : Nat.Prime 662) (hp2 : Nat.Prime (2 * 662 + 1)) (hp3 : Nat.Prime (4 * 662 + 3)) (hp4 : Nat.Prime (8 * 662 + 7)) : ∃ j : ℕ, g^[j] (8 * 662 + 7) ≤ 662 :=
  absurd hp1 (by norm_num)
private theorem exists_663 (hp1 : Nat.Prime 663) (hp2 : Nat.Prime (2 * 663 + 1)) (hp3 : Nat.Prime (4 * 663 + 3)) (hp4 : Nat.Prime (8 * 663 + 7)) : ∃ j : ℕ, g^[j] (8 * 663 + 7) ≤ 663 :=
  absurd hp1 (by norm_num)
private theorem exists_664 (hp1 : Nat.Prime 664) (hp2 : Nat.Prime (2 * 664 + 1)) (hp3 : Nat.Prime (4 * 664 + 3)) (hp4 : Nat.Prime (8 * 664 + 7)) : ∃ j : ℕ, g^[j] (8 * 664 + 7) ≤ 664 :=
  absurd hp1 (by norm_num)
private theorem exists_665 (hp1 : Nat.Prime 665) (hp2 : Nat.Prime (2 * 665 + 1)) (hp3 : Nat.Prime (4 * 665 + 3)) (hp4 : Nat.Prime (8 * 665 + 7)) : ∃ j : ℕ, g^[j] (8 * 665 + 7) ≤ 665 :=
  absurd hp1 (by norm_num)
private theorem exists_666 (hp1 : Nat.Prime 666) (hp2 : Nat.Prime (2 * 666 + 1)) (hp3 : Nat.Prime (4 * 666 + 3)) (hp4 : Nat.Prime (8 * 666 + 7)) : ∃ j : ℕ, g^[j] (8 * 666 + 7) ≤ 666 :=
  absurd hp1 (by norm_num)
private theorem exists_667 (hp1 : Nat.Prime 667) (hp2 : Nat.Prime (2 * 667 + 1)) (hp3 : Nat.Prime (4 * 667 + 3)) (hp4 : Nat.Prime (8 * 667 + 7)) : ∃ j : ℕ, g^[j] (8 * 667 + 7) ≤ 667 :=
  absurd hp1 (by norm_num)
private theorem exists_668 (hp1 : Nat.Prime 668) (hp2 : Nat.Prime (2 * 668 + 1)) (hp3 : Nat.Prime (4 * 668 + 3)) (hp4 : Nat.Prime (8 * 668 + 7)) : ∃ j : ℕ, g^[j] (8 * 668 + 7) ≤ 668 :=
  absurd hp1 (by norm_num)
private theorem exists_669 (hp1 : Nat.Prime 669) (hp2 : Nat.Prime (2 * 669 + 1)) (hp3 : Nat.Prime (4 * 669 + 3)) (hp4 : Nat.Prime (8 * 669 + 7)) : ∃ j : ℕ, g^[j] (8 * 669 + 7) ≤ 669 :=
  absurd hp1 (by norm_num)
private theorem exists_670 (hp1 : Nat.Prime 670) (hp2 : Nat.Prime (2 * 670 + 1)) (hp3 : Nat.Prime (4 * 670 + 3)) (hp4 : Nat.Prime (8 * 670 + 7)) : ∃ j : ℕ, g^[j] (8 * 670 + 7) ≤ 670 :=
  absurd hp1 (by norm_num)
private theorem exists_671 (hp1 : Nat.Prime 671) (hp2 : Nat.Prime (2 * 671 + 1)) (hp3 : Nat.Prime (4 * 671 + 3)) (hp4 : Nat.Prime (8 * 671 + 7)) : ∃ j : ℕ, g^[j] (8 * 671 + 7) ≤ 671 :=
  absurd hp1 (by norm_num)
private theorem exists_672 (hp1 : Nat.Prime 672) (hp2 : Nat.Prime (2 * 672 + 1)) (hp3 : Nat.Prime (4 * 672 + 3)) (hp4 : Nat.Prime (8 * 672 + 7)) : ∃ j : ℕ, g^[j] (8 * 672 + 7) ≤ 672 :=
  absurd hp1 (by norm_num)
private theorem exists_673 (hp1 : Nat.Prime 673) (hp2 : Nat.Prime (2 * 673 + 1)) (hp3 : Nat.Prime (4 * 673 + 3)) (hp4 : Nat.Prime (8 * 673 + 7)) : ∃ j : ℕ, g^[j] (8 * 673 + 7) ≤ 673 :=
  absurd hp2 (by norm_num)
private theorem exists_674 (hp1 : Nat.Prime 674) (hp2 : Nat.Prime (2 * 674 + 1)) (hp3 : Nat.Prime (4 * 674 + 3)) (hp4 : Nat.Prime (8 * 674 + 7)) : ∃ j : ℕ, g^[j] (8 * 674 + 7) ≤ 674 :=
  absurd hp1 (by norm_num)
private theorem exists_675 (hp1 : Nat.Prime 675) (hp2 : Nat.Prime (2 * 675 + 1)) (hp3 : Nat.Prime (4 * 675 + 3)) (hp4 : Nat.Prime (8 * 675 + 7)) : ∃ j : ℕ, g^[j] (8 * 675 + 7) ≤ 675 :=
  absurd hp1 (by norm_num)
private theorem exists_676 (hp1 : Nat.Prime 676) (hp2 : Nat.Prime (2 * 676 + 1)) (hp3 : Nat.Prime (4 * 676 + 3)) (hp4 : Nat.Prime (8 * 676 + 7)) : ∃ j : ℕ, g^[j] (8 * 676 + 7) ≤ 676 :=
  absurd hp1 (by norm_num)
private theorem exists_677 (hp1 : Nat.Prime 677) (hp2 : Nat.Prime (2 * 677 + 1)) (hp3 : Nat.Prime (4 * 677 + 3)) (hp4 : Nat.Prime (8 * 677 + 7)) : ∃ j : ℕ, g^[j] (8 * 677 + 7) ≤ 677 :=
  absurd hp2 (by norm_num)
private theorem exists_678 (hp1 : Nat.Prime 678) (hp2 : Nat.Prime (2 * 678 + 1)) (hp3 : Nat.Prime (4 * 678 + 3)) (hp4 : Nat.Prime (8 * 678 + 7)) : ∃ j : ℕ, g^[j] (8 * 678 + 7) ≤ 678 :=
  absurd hp1 (by norm_num)
private theorem exists_679 (hp1 : Nat.Prime 679) (hp2 : Nat.Prime (2 * 679 + 1)) (hp3 : Nat.Prime (4 * 679 + 3)) (hp4 : Nat.Prime (8 * 679 + 7)) : ∃ j : ℕ, g^[j] (8 * 679 + 7) ≤ 679 :=
  absurd hp1 (by norm_num)
private theorem exists_680 (hp1 : Nat.Prime 680) (hp2 : Nat.Prime (2 * 680 + 1)) (hp3 : Nat.Prime (4 * 680 + 3)) (hp4 : Nat.Prime (8 * 680 + 7)) : ∃ j : ℕ, g^[j] (8 * 680 + 7) ≤ 680 :=
  absurd hp1 (by norm_num)
private theorem exists_681 (hp1 : Nat.Prime 681) (hp2 : Nat.Prime (2 * 681 + 1)) (hp3 : Nat.Prime (4 * 681 + 3)) (hp4 : Nat.Prime (8 * 681 + 7)) : ∃ j : ℕ, g^[j] (8 * 681 + 7) ≤ 681 :=
  absurd hp1 (by norm_num)
private theorem exists_682 (hp1 : Nat.Prime 682) (hp2 : Nat.Prime (2 * 682 + 1)) (hp3 : Nat.Prime (4 * 682 + 3)) (hp4 : Nat.Prime (8 * 682 + 7)) : ∃ j : ℕ, g^[j] (8 * 682 + 7) ≤ 682 :=
  absurd hp1 (by norm_num)
private theorem exists_683 (hp1 : Nat.Prime 683) (hp2 : Nat.Prime (2 * 683 + 1)) (hp3 : Nat.Prime (4 * 683 + 3)) (hp4 : Nat.Prime (8 * 683 + 7)) : ∃ j : ℕ, g^[j] (8 * 683 + 7) ≤ 683 :=
  absurd hp3 (by norm_num)
private theorem exists_684 (hp1 : Nat.Prime 684) (hp2 : Nat.Prime (2 * 684 + 1)) (hp3 : Nat.Prime (4 * 684 + 3)) (hp4 : Nat.Prime (8 * 684 + 7)) : ∃ j : ℕ, g^[j] (8 * 684 + 7) ≤ 684 :=
  absurd hp1 (by norm_num)
private theorem exists_685 (hp1 : Nat.Prime 685) (hp2 : Nat.Prime (2 * 685 + 1)) (hp3 : Nat.Prime (4 * 685 + 3)) (hp4 : Nat.Prime (8 * 685 + 7)) : ∃ j : ℕ, g^[j] (8 * 685 + 7) ≤ 685 :=
  absurd hp1 (by norm_num)
private theorem exists_686 (hp1 : Nat.Prime 686) (hp2 : Nat.Prime (2 * 686 + 1)) (hp3 : Nat.Prime (4 * 686 + 3)) (hp4 : Nat.Prime (8 * 686 + 7)) : ∃ j : ℕ, g^[j] (8 * 686 + 7) ≤ 686 :=
  absurd hp1 (by norm_num)
private theorem exists_687 (hp1 : Nat.Prime 687) (hp2 : Nat.Prime (2 * 687 + 1)) (hp3 : Nat.Prime (4 * 687 + 3)) (hp4 : Nat.Prime (8 * 687 + 7)) : ∃ j : ℕ, g^[j] (8 * 687 + 7) ≤ 687 :=
  absurd hp1 (by norm_num)
private theorem exists_688 (hp1 : Nat.Prime 688) (hp2 : Nat.Prime (2 * 688 + 1)) (hp3 : Nat.Prime (4 * 688 + 3)) (hp4 : Nat.Prime (8 * 688 + 7)) : ∃ j : ℕ, g^[j] (8 * 688 + 7) ≤ 688 :=
  absurd hp1 (by norm_num)
private theorem exists_689 (hp1 : Nat.Prime 689) (hp2 : Nat.Prime (2 * 689 + 1)) (hp3 : Nat.Prime (4 * 689 + 3)) (hp4 : Nat.Prime (8 * 689 + 7)) : ∃ j : ℕ, g^[j] (8 * 689 + 7) ≤ 689 :=
  absurd hp1 (by norm_num)
private theorem exists_690 (hp1 : Nat.Prime 690) (hp2 : Nat.Prime (2 * 690 + 1)) (hp3 : Nat.Prime (4 * 690 + 3)) (hp4 : Nat.Prime (8 * 690 + 7)) : ∃ j : ℕ, g^[j] (8 * 690 + 7) ≤ 690 :=
  absurd hp1 (by norm_num)
private theorem exists_691 (hp1 : Nat.Prime 691) (hp2 : Nat.Prime (2 * 691 + 1)) (hp3 : Nat.Prime (4 * 691 + 3)) (hp4 : Nat.Prime (8 * 691 + 7)) : ∃ j : ℕ, g^[j] (8 * 691 + 7) ≤ 691 :=
  absurd hp2 (by norm_num)
private theorem exists_692 (hp1 : Nat.Prime 692) (hp2 : Nat.Prime (2 * 692 + 1)) (hp3 : Nat.Prime (4 * 692 + 3)) (hp4 : Nat.Prime (8 * 692 + 7)) : ∃ j : ℕ, g^[j] (8 * 692 + 7) ≤ 692 :=
  absurd hp1 (by norm_num)
private theorem exists_693 (hp1 : Nat.Prime 693) (hp2 : Nat.Prime (2 * 693 + 1)) (hp3 : Nat.Prime (4 * 693 + 3)) (hp4 : Nat.Prime (8 * 693 + 7)) : ∃ j : ℕ, g^[j] (8 * 693 + 7) ≤ 693 :=
  absurd hp1 (by norm_num)
private theorem exists_694 (hp1 : Nat.Prime 694) (hp2 : Nat.Prime (2 * 694 + 1)) (hp3 : Nat.Prime (4 * 694 + 3)) (hp4 : Nat.Prime (8 * 694 + 7)) : ∃ j : ℕ, g^[j] (8 * 694 + 7) ≤ 694 :=
  absurd hp1 (by norm_num)
private theorem exists_695 (hp1 : Nat.Prime 695) (hp2 : Nat.Prime (2 * 695 + 1)) (hp3 : Nat.Prime (4 * 695 + 3)) (hp4 : Nat.Prime (8 * 695 + 7)) : ∃ j : ℕ, g^[j] (8 * 695 + 7) ≤ 695 :=
  absurd hp1 (by norm_num)
private theorem exists_696 (hp1 : Nat.Prime 696) (hp2 : Nat.Prime (2 * 696 + 1)) (hp3 : Nat.Prime (4 * 696 + 3)) (hp4 : Nat.Prime (8 * 696 + 7)) : ∃ j : ℕ, g^[j] (8 * 696 + 7) ≤ 696 :=
  absurd hp1 (by norm_num)
private theorem exists_697 (hp1 : Nat.Prime 697) (hp2 : Nat.Prime (2 * 697 + 1)) (hp3 : Nat.Prime (4 * 697 + 3)) (hp4 : Nat.Prime (8 * 697 + 7)) : ∃ j : ℕ, g^[j] (8 * 697 + 7) ≤ 697 :=
  absurd hp1 (by norm_num)
private theorem exists_698 (hp1 : Nat.Prime 698) (hp2 : Nat.Prime (2 * 698 + 1)) (hp3 : Nat.Prime (4 * 698 + 3)) (hp4 : Nat.Prime (8 * 698 + 7)) : ∃ j : ℕ, g^[j] (8 * 698 + 7) ≤ 698 :=
  absurd hp1 (by norm_num)
private theorem exists_699 (hp1 : Nat.Prime 699) (hp2 : Nat.Prime (2 * 699 + 1)) (hp3 : Nat.Prime (4 * 699 + 3)) (hp4 : Nat.Prime (8 * 699 + 7)) : ∃ j : ℕ, g^[j] (8 * 699 + 7) ≤ 699 :=
  absurd hp1 (by norm_num)
private theorem exists_700 (hp1 : Nat.Prime 700) (hp2 : Nat.Prime (2 * 700 + 1)) (hp3 : Nat.Prime (4 * 700 + 3)) (hp4 : Nat.Prime (8 * 700 + 7)) : ∃ j : ℕ, g^[j] (8 * 700 + 7) ≤ 700 :=
  absurd hp1 (by norm_num)

private theorem block_551_575 (p : ℕ) (hlo : 551 ≤ p) (hhi : p ≤ 575) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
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
private theorem block_576_600 (p : ℕ) (hlo : 576 ≤ p) (hhi : p ≤ 600) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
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
private theorem block_601_625 (p : ℕ) (hlo : 601 ≤ p) (hhi : p ≤ 625) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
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
  · exact exists_611 h0 h1 h2 h3
  · exact exists_612 h0 h1 h2 h3
  · exact exists_613 h0 h1 h2 h3
  · exact exists_614 h0 h1 h2 h3
  · exact exists_615 h0 h1 h2 h3
  · exact exists_616 h0 h1 h2 h3
  · exact exists_617 h0 h1 h2 h3
  · exact exists_618 h0 h1 h2 h3
  · exact exists_619 h0 h1 h2 h3
  · exact exists_620 h0 h1 h2 h3
  · exact exists_621 h0 h1 h2 h3
  · exact exists_622 h0 h1 h2 h3
  · exact exists_623 h0 h1 h2 h3
  · exact exists_624 h0 h1 h2 h3
  · exact exists_625 h0 h1 h2 h3
private theorem block_626_650 (p : ℕ) (hlo : 626 ≤ p) (hhi : p ≤ 650) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_626 h0 h1 h2 h3
  · exact exists_627 h0 h1 h2 h3
  · exact exists_628 h0 h1 h2 h3
  · exact exists_629 h0 h1 h2 h3
  · exact exists_630 h0 h1 h2 h3
  · exact exists_631 h0 h1 h2 h3
  · exact exists_632 h0 h1 h2 h3
  · exact exists_633 h0 h1 h2 h3
  · exact exists_634 h0 h1 h2 h3
  · exact exists_635 h0 h1 h2 h3
  · exact exists_636 h0 h1 h2 h3
  · exact exists_637 h0 h1 h2 h3
  · exact exists_638 h0 h1 h2 h3
  · exact exists_639 h0 h1 h2 h3
  · exact exists_640 h0 h1 h2 h3
  · exact exists_641 h0 h1 h2 h3
  · exact exists_642 h0 h1 h2 h3
  · exact exists_643 h0 h1 h2 h3
  · exact exists_644 h0 h1 h2 h3
  · exact exists_645 h0 h1 h2 h3
  · exact exists_646 h0 h1 h2 h3
  · exact exists_647 h0 h1 h2 h3
  · exact exists_648 h0 h1 h2 h3
  · exact exists_649 h0 h1 h2 h3
  · exact exists_650 h0 h1 h2 h3
private theorem block_651_675 (p : ℕ) (hlo : 651 ≤ p) (hhi : p ≤ 675) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_651 h0 h1 h2 h3
  · exact exists_652 h0 h1 h2 h3
  · exact exists_653 h0 h1 h2 h3
  · exact exists_654 h0 h1 h2 h3
  · exact exists_655 h0 h1 h2 h3
  · exact exists_656 h0 h1 h2 h3
  · exact exists_657 h0 h1 h2 h3
  · exact exists_658 h0 h1 h2 h3
  · exact exists_659 h0 h1 h2 h3
  · exact exists_660 h0 h1 h2 h3
  · exact exists_661 h0 h1 h2 h3
  · exact exists_662 h0 h1 h2 h3
  · exact exists_663 h0 h1 h2 h3
  · exact exists_664 h0 h1 h2 h3
  · exact exists_665 h0 h1 h2 h3
  · exact exists_666 h0 h1 h2 h3
  · exact exists_667 h0 h1 h2 h3
  · exact exists_668 h0 h1 h2 h3
  · exact exists_669 h0 h1 h2 h3
  · exact exists_670 h0 h1 h2 h3
  · exact exists_671 h0 h1 h2 h3
  · exact exists_672 h0 h1 h2 h3
  · exact exists_673 h0 h1 h2 h3
  · exact exists_674 h0 h1 h2 h3
  · exact exists_675 h0 h1 h2 h3
private theorem block_676_700 (p : ℕ) (hlo : 676 ≤ p) (hhi : p ≤ 700) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_676 h0 h1 h2 h3
  · exact exists_677 h0 h1 h2 h3
  · exact exists_678 h0 h1 h2 h3
  · exact exists_679 h0 h1 h2 h3
  · exact exists_680 h0 h1 h2 h3
  · exact exists_681 h0 h1 h2 h3
  · exact exists_682 h0 h1 h2 h3
  · exact exists_683 h0 h1 h2 h3
  · exact exists_684 h0 h1 h2 h3
  · exact exists_685 h0 h1 h2 h3
  · exact exists_686 h0 h1 h2 h3
  · exact exists_687 h0 h1 h2 h3
  · exact exists_688 h0 h1 h2 h3
  · exact exists_689 h0 h1 h2 h3
  · exact exists_690 h0 h1 h2 h3
  · exact exists_691 h0 h1 h2 h3
  · exact exists_692 h0 h1 h2 h3
  · exact exists_693 h0 h1 h2 h3
  · exact exists_694 h0 h1 h2 h3
  · exact exists_695 h0 h1 h2 h3
  · exact exists_696 h0 h1 h2 h3
  · exact exists_697 h0 h1 h2 h3
  · exact exists_698 h0 h1 h2 h3
  · exact exists_699 h0 h1 h2 h3
  · exact exists_700 h0 h1 h2 h3

private theorem of_range (p : ℕ) (hlo : 551 ≤ p) (hN : p ≤ 700) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  rcases Nat.lt_or_ge p 576 with h576 | h576
  · exact block_551_575 p hlo (Nat.lt_succ_iff.mp h576) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 601 with h601 | h601
  · exact block_576_600 p h576 (Nat.lt_succ_iff.mp h601) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 626 with h626 | h626
  · exact block_601_625 p h601 (Nat.lt_succ_iff.mp h626) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 651 with h651 | h651
  · exact block_626_650 p h626 (Nat.lt_succ_iff.mp h651) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 676 with h676 | h676
  · exact block_651_675 p h651 (Nat.lt_succ_iff.mp h676) h0 h1 h2 h3
  exact block_676_700 p h676 hN h0 h1 h2 h3

def H1 : Prop := ∀ p : ℕ, 550 < p → p ≤ 700 → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

def H2 : Prop := ∀ p : ℕ, 700 < p → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2 h3
  have hl : 551 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2 a3
  by_cases hle : p ≤ 700
  · exact h1 p hlo hle a0 a1 a2 a3
  · exact h2 p (by omega) a0 a1 a2 a3

end OMA.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1_H2_R1
