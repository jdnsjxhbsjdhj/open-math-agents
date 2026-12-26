import OMAReductions.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (hpos : 0 < 601) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 601)) (h69984 : 601 % 69984 ≠ 0) (h8 : 601 % 8 ≠ 0) (h26 : 601 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(601:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hpos : 0 < 602) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 602)) (h69984 : 602 % 69984 ≠ 0) (h8 : 602 % 8 ≠ 0) (h26 : 602 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(602:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hpos : 0 < 603) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 603)) (h69984 : 603 % 69984 ≠ 0) (h8 : 603 % 8 ≠ 0) (h26 : 603 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(603:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hpos : 0 < 604) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 604)) (h69984 : 604 % 69984 ≠ 0) (h8 : 604 % 8 ≠ 0) (h26 : 604 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(604:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hpos : 0 < 605) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 605)) (h69984 : 605 % 69984 ≠ 0) (h8 : 605 % 8 ≠ 0) (h26 : 605 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(605:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2395, 179, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hpos : 0 < 606) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 606)) (h69984 : 606 % 69984 ≠ 0) (h8 : 606 % 8 ≠ 0) (h26 : 606 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(606:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨344, 49, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hpos : 0 < 607) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 607)) (h69984 : 607 % 69984 ≠ 0) (h8 : 607 % 8 ≠ 0) (h26 : 607 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(607:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hpos : 0 < 608) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 608)) (h69984 : 608 % 69984 ≠ 0) (h8 : 608 % 8 ≠ 0) (h26 : 608 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(608:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_609 (hpos : 0 < 609) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 609)) (h69984 : 609 % 69984 ≠ 0) (h8 : 609 % 8 ≠ 0) (h26 : 609 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(609:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hpos : 0 < 610) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 610)) (h69984 : 610 % 69984 ≠ 0) (h8 : 610 % 8 ≠ 0) (h26 : 610 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(610:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hpos : 0 < 611) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 611)) (h69984 : 611 % 69984 ≠ 0) (h8 : 611 % 8 ≠ 0) (h26 : 611 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(611:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hpos : 0 < 612) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 612)) (h69984 : 612 % 69984 ≠ 0) (h8 : 612 % 8 ≠ 0) (h26 : 612 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(612:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨218, 36, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hpos : 0 < 613) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 613)) (h69984 : 613 % 69984 ≠ 0) (h8 : 613 % 8 ≠ 0) (h26 : 613 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(613:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hpos : 0 < 614) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 614)) (h69984 : 614 % 69984 ≠ 0) (h8 : 614 % 8 ≠ 0) (h26 : 614 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(614:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8369, 371, 66, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hpos : 0 < 615) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 615)) (h69984 : 615 % 69984 ≠ 0) (h8 : 615 % 8 ≠ 0) (h26 : 615 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(615:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hpos : 0 < 616) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 616)) (h69984 : 616 % 69984 ≠ 0) (h8 : 616 % 8 ≠ 0) (h26 : 616 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(616:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_617 (hpos : 0 < 617) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 617)) (h69984 : 617 % 69984 ≠ 0) (h8 : 617 % 8 ≠ 0) (h26 : 617 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(617:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hpos : 0 < 618) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 618)) (h69984 : 618 % 69984 ≠ 0) (h8 : 618 % 8 ≠ 0) (h26 : 618 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(618:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5404, 93, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hpos : 0 < 619) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 619)) (h69984 : 619 % 69984 ≠ 0) (h8 : 619 % 8 ≠ 0) (h26 : 619 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(619:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_620 (hpos : 0 < 620) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 620)) (h69984 : 620 % 69984 ≠ 0) (h8 : 620 % 8 ≠ 0) (h26 : 620 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(620:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (hpos : 0 < 621) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 621)) (h69984 : 621 % 69984 ≠ 0) (h8 : 621 % 8 ≠ 0) (h26 : 621 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(621:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hpos : 0 < 622) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 622)) (h69984 : 622 % 69984 ≠ 0) (h8 : 622 % 8 ≠ 0) (h26 : 622 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(622:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hpos : 0 < 623) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 623)) (h69984 : 623 % 69984 ≠ 0) (h8 : 623 % 8 ≠ 0) (h26 : 623 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(623:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hpos : 0 < 624) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 624)) (h69984 : 624 % 69984 ≠ 0) (h8 : 624 % 8 ≠ 0) (h26 : 624 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(624:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_625 (hpos : 0 < 625) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 625)) (h69984 : 625 % 69984 ≠ 0) (h8 : 625 % 8 ≠ 0) (h26 : 625 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(625:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨245, 39, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hpos : 0 < 626) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 626)) (h69984 : 626 % 69984 ≠ 0) (h8 : 626 % 8 ≠ 0) (h26 : 626 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(626:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hpos : 0 < 627) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 627)) (h69984 : 627 % 69984 ≠ 0) (h8 : 627 % 8 ≠ 0) (h26 : 627 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(627:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hpos : 0 < 628) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 628)) (h69984 : 628 % 69984 ≠ 0) (h8 : 628 % 8 ≠ 0) (h26 : 628 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(628:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hpos : 0 < 629) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 629)) (h69984 : 629 % 69984 ≠ 0) (h8 : 629 % 8 ≠ 0) (h26 : 629 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(629:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨87, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hpos : 0 < 630) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 630)) (h69984 : 630 % 69984 ≠ 0) (h8 : 630 % 8 ≠ 0) (h26 : 630 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(630:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨147, 27, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hpos : 0 < 631) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 631)) (h69984 : 631 % 69984 ≠ 0) (h8 : 631 % 8 ≠ 0) (h26 : 631 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(631:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨75, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hpos : 0 < 632) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 632)) (h69984 : 632 % 69984 ≠ 0) (h8 : 632 % 8 ≠ 0) (h26 : 632 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(632:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_633 (hpos : 0 < 633) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 633)) (h69984 : 633 % 69984 ≠ 0) (h8 : 633 % 8 ≠ 0) (h26 : 633 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(633:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hpos : 0 < 634) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 634)) (h69984 : 634 % 69984 ≠ 0) (h8 : 634 % 8 ≠ 0) (h26 : 634 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(634:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hpos : 0 < 635) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 635)) (h69984 : 635 % 69984 ≠ 0) (h8 : 635 % 8 ≠ 0) (h26 : 635 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(635:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hpos : 0 < 636) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 636)) (h69984 : 636 % 69984 ≠ 0) (h8 : 636 % 8 ≠ 0) (h26 : 636 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(636:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hpos : 0 < 637) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 637)) (h69984 : 637 % 69984 ≠ 0) (h8 : 637 % 8 ≠ 0) (h26 : 637 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(637:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨85, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hpos : 0 < 638) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 638)) (h69984 : 638 % 69984 ≠ 0) (h8 : 638 % 8 ≠ 0) (h26 : 638 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(638:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hpos : 0 < 639) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 639)) (h69984 : 639 % 69984 ≠ 0) (h8 : 639 % 8 ≠ 0) (h26 : 639 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(639:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hpos : 0 < 640) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 640)) (h69984 : 640 % 69984 ≠ 0) (h8 : 640 % 8 ≠ 0) (h26 : 640 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(640:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_641 (hpos : 0 < 641) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 641)) (h69984 : 641 % 69984 ≠ 0) (h8 : 641 % 8 ≠ 0) (h26 : 641 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(641:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hpos : 0 < 642) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 642)) (h69984 : 642 % 69984 ≠ 0) (h8 : 642 % 8 ≠ 0) (h26 : 642 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(642:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨469, 39, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hpos : 0 < 643) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 643)) (h69984 : 643 % 69984 ≠ 0) (h8 : 643 % 8 ≠ 0) (h26 : 643 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(643:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hpos : 0 < 644) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 644)) (h69984 : 644 % 69984 ≠ 0) (h8 : 644 % 8 ≠ 0) (h26 : 644 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(644:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hpos : 0 < 645) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 645)) (h69984 : 645 % 69984 ≠ 0) (h8 : 645 % 8 ≠ 0) (h26 : 645 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(645:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_646 (hpos : 0 < 646) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 646)) (h69984 : 646 % 69984 ≠ 0) (h8 : 646 % 8 ≠ 0) (h26 : 646 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(646:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨422, 53, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hpos : 0 < 647) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 647)) (h69984 : 647 % 69984 ≠ 0) (h8 : 647 % 8 ≠ 0) (h26 : 647 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(647:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hpos : 0 < 648) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 648)) (h69984 : 648 % 69984 ≠ 0) (h8 : 648 % 8 ≠ 0) (h26 : 648 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(648:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_649 (hpos : 0 < 649) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 649)) (h69984 : 649 % 69984 ≠ 0) (h8 : 649 % 8 ≠ 0) (h26 : 649 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(649:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hpos : 0 < 650) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 650)) (h69984 : 650 % 69984 ≠ 0) (h8 : 650 % 8 ≠ 0) (h26 : 650 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(650:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨130, 25, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (hpos : 0 < 651) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 651)) (h69984 : 651 % 69984 ≠ 0) (h8 : 651 % 8 ≠ 0) (h26 : 651 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(651:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 9, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hpos : 0 < 652) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 652)) (h69984 : 652 % 69984 ≠ 0) (h8 : 652 % 8 ≠ 0) (h26 : 652 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(652:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (hpos : 0 < 653) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 653)) (h69984 : 653 % 69984 ≠ 0) (h8 : 653 % 8 ≠ 0) (h26 : 653 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(653:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨171, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hpos : 0 < 654) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 654)) (h69984 : 654 % 69984 ≠ 0) (h8 : 654 % 8 ≠ 0) (h26 : 654 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(654:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨201, 11, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (hpos : 0 < 655) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 655)) (h69984 : 655 % 69984 ≠ 0) (h8 : 655 % 8 ≠ 0) (h26 : 655 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(655:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨599, 65, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hpos : 0 < 656) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 656)) (h69984 : 656 % 69984 ≠ 0) (h8 : 656 % 8 ≠ 0) (h26 : 656 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(656:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_657 (hpos : 0 < 657) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 657)) (h69984 : 657 % 69984 ≠ 0) (h8 : 657 % 8 ≠ 0) (h26 : 657 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(657:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hpos : 0 < 658) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 658)) (h69984 : 658 % 69984 ≠ 0) (h8 : 658 % 8 ≠ 0) (h26 : 658 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(658:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hpos : 0 < 659) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 659)) (h69984 : 659 % 69984 ≠ 0) (h8 : 659 % 8 ≠ 0) (h26 : 659 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(659:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hpos : 0 < 660) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 660)) (h69984 : 660 % 69984 ≠ 0) (h8 : 660 % 8 ≠ 0) (h26 : 660 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(660:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨202, 12, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hpos : 0 < 661) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 661)) (h69984 : 661 % 69984 ≠ 0) (h8 : 661 % 8 ≠ 0) (h26 : 661 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(661:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨502, 63, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hpos : 0 < 662) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 662)) (h69984 : 662 % 69984 ≠ 0) (h8 : 662 % 8 ≠ 0) (h26 : 662 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(662:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2618, 181, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hpos : 0 < 663) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 663)) (h69984 : 663 % 69984 ≠ 0) (h8 : 663 % 8 ≠ 0) (h26 : 663 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(663:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hpos : 0 < 664) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 664)) (h69984 : 664 % 69984 ≠ 0) (h8 : 664 % 8 ≠ 0) (h26 : 664 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(664:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_665 (hpos : 0 < 665) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 665)) (h69984 : 665 % 69984 ≠ 0) (h8 : 665 % 8 ≠ 0) (h26 : 665 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(665:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hpos : 0 < 666) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 666)) (h69984 : 666 % 69984 ≠ 0) (h8 : 666 % 8 ≠ 0) (h26 : 666 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(666:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨304, 45, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hpos : 0 < 667) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 667)) (h69984 : 667 % 69984 ≠ 0) (h8 : 667 % 8 ≠ 0) (h26 : 667 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(667:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hpos : 0 < 668) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 668)) (h69984 : 668 % 69984 ≠ 0) (h8 : 668 % 8 ≠ 0) (h26 : 668 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(668:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hpos : 0 < 669) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 669)) (h69984 : 669 % 69984 ≠ 0) (h8 : 669 % 8 ≠ 0) (h26 : 669 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(669:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨129, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hpos : 0 < 670) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 670)) (h69984 : 670 % 69984 ≠ 0) (h8 : 670 % 8 ≠ 0) (h26 : 670 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(670:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (hpos : 0 < 671) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 671)) (h69984 : 671 % 69984 ≠ 0) (h8 : 671 % 8 ≠ 0) (h26 : 671 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(671:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_672 (hpos : 0 < 672) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 672)) (h69984 : 672 % 69984 ≠ 0) (h8 : 672 % 8 ≠ 0) (h26 : 672 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(672:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_673 (hpos : 0 < 673) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 673)) (h69984 : 673 % 69984 ≠ 0) (h8 : 673 % 8 ≠ 0) (h26 : 673 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(673:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨103, 15, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hpos : 0 < 674) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 674)) (h69984 : 674 % 69984 ≠ 0) (h8 : 674 % 8 ≠ 0) (h26 : 674 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(674:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hpos : 0 < 675) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 675)) (h69984 : 675 % 69984 ≠ 0) (h8 : 675 % 8 ≠ 0) (h26 : 675 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(675:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨130, 24, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hpos : 0 < 676) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 676)) (h69984 : 676 % 69984 ≠ 0) (h8 : 676 % 8 ≠ 0) (h26 : 676 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(676:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (hpos : 0 < 677) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 677)) (h69984 : 677 % 69984 ≠ 0) (h8 : 677 % 8 ≠ 0) (h26 : 677 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(677:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨631, 19, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hpos : 0 < 678) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 678)) (h69984 : 678 % 69984 ≠ 0) (h8 : 678 % 8 ≠ 0) (h26 : 678 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(678:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hpos : 0 < 679) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 679)) (h69984 : 679 % 69984 ≠ 0) (h8 : 679 % 8 ≠ 0) (h26 : 679 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(679:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (hpos : 0 < 680) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 680)) (h69984 : 680 % 69984 ≠ 0) (h8 : 680 % 8 ≠ 0) (h26 : 680 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(680:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_681 (hpos : 0 < 681) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 681)) (h69984 : 681 % 69984 ≠ 0) (h8 : 681 % 8 ≠ 0) (h26 : 681 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(681:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨94, 19, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hpos : 0 < 682) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 682)) (h69984 : 682 % 69984 ≠ 0) (h8 : 682 % 8 ≠ 0) (h26 : 682 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(682:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨105, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (hpos : 0 < 683) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 683)) (h69984 : 683 % 69984 ≠ 0) (h8 : 683 % 8 ≠ 0) (h26 : 683 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(683:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hpos : 0 < 684) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 684)) (h69984 : 684 % 69984 ≠ 0) (h8 : 684 % 8 ≠ 0) (h26 : 684 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(684:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (hpos : 0 < 685) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 685)) (h69984 : 685 % 69984 ≠ 0) (h8 : 685 % 8 ≠ 0) (h26 : 685 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(685:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨143, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hpos : 0 < 686) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 686)) (h69984 : 686 % 69984 ≠ 0) (h8 : 686 % 8 ≠ 0) (h26 : 686 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(686:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hpos : 0 < 687) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 687)) (h69984 : 687 % 69984 ≠ 0) (h8 : 687 % 8 ≠ 0) (h26 : 687 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(687:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨60, 8, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hpos : 0 < 688) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 688)) (h69984 : 688 % 69984 ≠ 0) (h8 : 688 % 8 ≠ 0) (h26 : 688 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(688:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_689 (hpos : 0 < 689) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 689)) (h69984 : 689 % 69984 ≠ 0) (h8 : 689 % 8 ≠ 0) (h26 : 689 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(689:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨71, 16, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hpos : 0 < 690) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 690)) (h69984 : 690 % 69984 ≠ 0) (h8 : 690 % 8 ≠ 0) (h26 : 690 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(690:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨245, 39, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hpos : 0 < 691) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 691)) (h69984 : 691 % 69984 ≠ 0) (h8 : 691 % 8 ≠ 0) (h26 : 691 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(691:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hpos : 0 < 692) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 692)) (h69984 : 692 % 69984 ≠ 0) (h8 : 692 % 8 ≠ 0) (h26 : 692 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(692:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hpos : 0 < 693) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 693)) (h69984 : 693 % 69984 ≠ 0) (h8 : 693 % 8 ≠ 0) (h26 : 693 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(693:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hpos : 0 < 694) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 694)) (h69984 : 694 % 69984 ≠ 0) (h8 : 694 % 8 ≠ 0) (h26 : 694 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(694:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hpos : 0 < 695) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 695)) (h69984 : 695 % 69984 ≠ 0) (h8 : 695 % 8 ≠ 0) (h26 : 695 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(695:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hpos : 0 < 696) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 696)) (h69984 : 696 % 69984 ≠ 0) (h8 : 696 % 8 ≠ 0) (h26 : 696 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(696:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_697 (hpos : 0 < 697) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 697)) (h69984 : 697 % 69984 ≠ 0) (h8 : 697 % 8 ≠ 0) (h26 : 697 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(697:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_698 (hpos : 0 < 698) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 698)) (h69984 : 698 % 69984 ≠ 0) (h8 : 698 % 8 ≠ 0) (h26 : 698 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(698:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨119, 23, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hpos : 0 < 699) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 699)) (h69984 : 699 % 69984 ≠ 0) (h8 : 699 % 8 ≠ 0) (h26 : 699 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(699:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hpos : 0 < 700) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 700)) (h69984 : 700 % 69984 ≠ 0) (h8 : 700 % 8 ≠ 0) (h26 : 700 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(700:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hpos : 0 < 701) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 701)) (h69984 : 701 % 69984 ≠ 0) (h8 : 701 % 8 ≠ 0) (h26 : 701 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(701:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hpos : 0 < 702) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 702)) (h69984 : 702 % 69984 ≠ 0) (h8 : 702 % 8 ≠ 0) (h26 : 702 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(702:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hpos : 0 < 703) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 703)) (h69984 : 703 % 69984 ≠ 0) (h8 : 703 % 8 ≠ 0) (h26 : 703 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(703:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hpos : 0 < 704) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 704)) (h69984 : 704 % 69984 ≠ 0) (h8 : 704 % 8 ≠ 0) (h26 : 704 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(704:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_705 (hpos : 0 < 705) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 705)) (h69984 : 705 % 69984 ≠ 0) (h8 : 705 % 8 ≠ 0) (h26 : 705 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(705:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hpos : 0 < 706) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 706)) (h69984 : 706 % 69984 ≠ 0) (h8 : 706 % 8 ≠ 0) (h26 : 706 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(706:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨228, 37, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hpos : 0 < 707) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 707)) (h69984 : 707 % 69984 ≠ 0) (h8 : 707 % 8 ≠ 0) (h26 : 707 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(707:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨290, 32, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hpos : 0 < 708) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 708)) (h69984 : 708 % 69984 ≠ 0) (h8 : 708 % 8 ≠ 0) (h26 : 708 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(708:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hpos : 0 < 709) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 709)) (h69984 : 709 % 69984 ≠ 0) (h8 : 709 % 8 ≠ 0) (h26 : 709 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(709:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨87, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hpos : 0 < 710) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 710)) (h69984 : 710 % 69984 ≠ 0) (h8 : 710 % 8 ≠ 0) (h26 : 710 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(710:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨86, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (hpos : 0 < 711) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 711)) (h69984 : 711 % 69984 ≠ 0) (h8 : 711 % 8 ≠ 0) (h26 : 711 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(711:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hpos : 0 < 712) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 712)) (h69984 : 712 % 69984 ≠ 0) (h8 : 712 % 8 ≠ 0) (h26 : 712 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(712:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_713 (hpos : 0 < 713) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 713)) (h69984 : 713 % 69984 ≠ 0) (h8 : 713 % 8 ≠ 0) (h26 : 713 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(713:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hpos : 0 < 714) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 714)) (h69984 : 714 % 69984 ≠ 0) (h8 : 714 % 8 ≠ 0) (h26 : 714 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(714:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hpos : 0 < 715) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 715)) (h69984 : 715 % 69984 ≠ 0) (h8 : 715 % 8 ≠ 0) (h26 : 715 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(715:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (hpos : 0 < 716) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 716)) (h69984 : 716 % 69984 ≠ 0) (h8 : 716 % 8 ≠ 0) (h26 : 716 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(716:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨308, 43, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hpos : 0 < 717) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 717)) (h69984 : 717 % 69984 ≠ 0) (h8 : 717 % 8 ≠ 0) (h26 : 717 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(717:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hpos : 0 < 718) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 718)) (h69984 : 718 % 69984 ≠ 0) (h8 : 718 % 8 ≠ 0) (h26 : 718 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(718:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hpos : 0 < 719) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 719)) (h69984 : 719 % 69984 ≠ 0) (h8 : 719 % 8 ≠ 0) (h26 : 719 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(719:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hpos : 0 < 720) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 720)) (h69984 : 720 % 69984 ≠ 0) (h8 : 720 % 8 ≠ 0) (h26 : 720 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(720:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_721 (hpos : 0 < 721) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 721)) (h69984 : 721 % 69984 ≠ 0) (h8 : 721 % 8 ≠ 0) (h26 : 721 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(721:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hpos : 0 < 722) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 722)) (h69984 : 722 % 69984 ≠ 0) (h8 : 722 % 8 ≠ 0) (h26 : 722 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(722:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨362, 1, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hpos : 0 < 723) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 723)) (h69984 : 723 % 69984 ≠ 0) (h8 : 723 % 8 ≠ 0) (h26 : 723 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(723:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_724 (hpos : 0 < 724) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 724)) (h69984 : 724 % 69984 ≠ 0) (h8 : 724 % 8 ≠ 0) (h26 : 724 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(724:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨106, 8, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hpos : 0 < 725) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 725)) (h69984 : 725 % 69984 ≠ 0) (h8 : 725 % 8 ≠ 0) (h26 : 725 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(725:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hpos : 0 < 726) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 726)) (h69984 : 726 % 69984 ≠ 0) (h8 : 726 % 8 ≠ 0) (h26 : 726 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(726:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1519, 99, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (hpos : 0 < 727) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 727)) (h69984 : 727 % 69984 ≠ 0) (h8 : 727 % 8 ≠ 0) (h26 : 727 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(727:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hpos : 0 < 728) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 728)) (h69984 : 728 % 69984 ≠ 0) (h8 : 728 % 8 ≠ 0) (h26 : 728 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(728:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_729 (hpos : 0 < 729) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 729)) (h69984 : 729 % 69984 ≠ 0) (h8 : 729 % 8 ≠ 0) (h26 : 729 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(729:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hpos : 0 < 730) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 730)) (h69984 : 730 % 69984 ≠ 0) (h8 : 730 % 8 ≠ 0) (h26 : 730 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(730:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hpos : 0 < 731) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 731)) (h69984 : 731 % 69984 ≠ 0) (h8 : 731 % 8 ≠ 0) (h26 : 731 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(731:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨73, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hpos : 0 < 732) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 732)) (h69984 : 732 % 69984 ≠ 0) (h8 : 732 % 8 ≠ 0) (h26 : 732 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(732:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hpos : 0 < 733) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 733)) (h69984 : 733 % 69984 ≠ 0) (h8 : 733 % 8 ≠ 0) (h26 : 733 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(733:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hpos : 0 < 734) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 734)) (h69984 : 734 % 69984 ≠ 0) (h8 : 734 % 8 ≠ 0) (h26 : 734 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(734:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hpos : 0 < 735) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 735)) (h69984 : 735 % 69984 ≠ 0) (h8 : 735 % 8 ≠ 0) (h26 : 735 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(735:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨992, 84, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hpos : 0 < 736) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 736)) (h69984 : 736 % 69984 ≠ 0) (h8 : 736 % 8 ≠ 0) (h26 : 736 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(736:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_737 (hpos : 0 < 737) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 737)) (h69984 : 737 % 69984 ≠ 0) (h8 : 737 % 8 ≠ 0) (h26 : 737 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(737:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hpos : 0 < 738) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 738)) (h69984 : 738 % 69984 ≠ 0) (h8 : 738 % 8 ≠ 0) (h26 : 738 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(738:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨100, 21, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hpos : 0 < 739) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 739)) (h69984 : 739 % 69984 ≠ 0) (h8 : 739 % 8 ≠ 0) (h26 : 739 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(739:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨626, 8, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hpos : 0 < 740) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 740)) (h69984 : 740 % 69984 ≠ 0) (h8 : 740 % 8 ≠ 0) (h26 : 740 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(740:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hpos : 0 < 741) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 741)) (h69984 : 741 % 69984 ≠ 0) (h8 : 741 % 8 ≠ 0) (h26 : 741 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(741:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hpos : 0 < 742) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 742)) (h69984 : 742 % 69984 ≠ 0) (h8 : 742 % 8 ≠ 0) (h26 : 742 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(742:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨367, 51, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hpos : 0 < 743) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 743)) (h69984 : 743 % 69984 ≠ 0) (h8 : 743 % 8 ≠ 0) (h26 : 743 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(743:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hpos : 0 < 744) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 744)) (h69984 : 744 % 69984 ≠ 0) (h8 : 744 % 8 ≠ 0) (h26 : 744 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(744:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_745 (hpos : 0 < 745) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 745)) (h69984 : 745 % 69984 ≠ 0) (h8 : 745 % 8 ≠ 0) (h26 : 745 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(745:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hpos : 0 < 746) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 746)) (h69984 : 746 % 69984 ≠ 0) (h8 : 746 % 8 ≠ 0) (h26 : 746 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(746:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70200, 1597, 171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hpos : 0 < 747) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 747)) (h69984 : 747 % 69984 ≠ 0) (h8 : 747 % 8 ≠ 0) (h26 : 747 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(747:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨55, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hpos : 0 < 748) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 748)) (h69984 : 748 % 69984 ≠ 0) (h8 : 748 % 8 ≠ 0) (h26 : 748 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(748:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hpos : 0 < 749) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 749)) (h69984 : 749 % 69984 ≠ 0) (h8 : 749 % 8 ≠ 0) (h26 : 749 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(749:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_750 (hpos : 0 < 750) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 750)) (h69984 : 750 % 69984 ≠ 0) (h8 : 750 % 8 ≠ 0) (h26 : 750 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(750:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨143, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_601 h0 h1 h2 h3 h4
  · exact exists_602 h0 h1 h2 h3 h4
  · exact exists_603 h0 h1 h2 h3 h4
  · exact exists_604 h0 h1 h2 h3 h4
  · exact exists_605 h0 h1 h2 h3 h4
  · exact exists_606 h0 h1 h2 h3 h4
  · exact exists_607 h0 h1 h2 h3 h4
  · exact exists_608 h0 h1 h2 h3 h4
  · exact exists_609 h0 h1 h2 h3 h4
  · exact exists_610 h0 h1 h2 h3 h4
  · exact exists_611 h0 h1 h2 h3 h4
  · exact exists_612 h0 h1 h2 h3 h4
  · exact exists_613 h0 h1 h2 h3 h4
  · exact exists_614 h0 h1 h2 h3 h4
  · exact exists_615 h0 h1 h2 h3 h4
  · exact exists_616 h0 h1 h2 h3 h4
  · exact exists_617 h0 h1 h2 h3 h4
  · exact exists_618 h0 h1 h2 h3 h4
  · exact exists_619 h0 h1 h2 h3 h4
  · exact exists_620 h0 h1 h2 h3 h4
  · exact exists_621 h0 h1 h2 h3 h4
  · exact exists_622 h0 h1 h2 h3 h4
  · exact exists_623 h0 h1 h2 h3 h4
  · exact exists_624 h0 h1 h2 h3 h4
  · exact exists_625 h0 h1 h2 h3 h4
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_626 h0 h1 h2 h3 h4
  · exact exists_627 h0 h1 h2 h3 h4
  · exact exists_628 h0 h1 h2 h3 h4
  · exact exists_629 h0 h1 h2 h3 h4
  · exact exists_630 h0 h1 h2 h3 h4
  · exact exists_631 h0 h1 h2 h3 h4
  · exact exists_632 h0 h1 h2 h3 h4
  · exact exists_633 h0 h1 h2 h3 h4
  · exact exists_634 h0 h1 h2 h3 h4
  · exact exists_635 h0 h1 h2 h3 h4
  · exact exists_636 h0 h1 h2 h3 h4
  · exact exists_637 h0 h1 h2 h3 h4
  · exact exists_638 h0 h1 h2 h3 h4
  · exact exists_639 h0 h1 h2 h3 h4
  · exact exists_640 h0 h1 h2 h3 h4
  · exact exists_641 h0 h1 h2 h3 h4
  · exact exists_642 h0 h1 h2 h3 h4
  · exact exists_643 h0 h1 h2 h3 h4
  · exact exists_644 h0 h1 h2 h3 h4
  · exact exists_645 h0 h1 h2 h3 h4
  · exact exists_646 h0 h1 h2 h3 h4
  · exact exists_647 h0 h1 h2 h3 h4
  · exact exists_648 h0 h1 h2 h3 h4
  · exact exists_649 h0 h1 h2 h3 h4
  · exact exists_650 h0 h1 h2 h3 h4
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_651 h0 h1 h2 h3 h4
  · exact exists_652 h0 h1 h2 h3 h4
  · exact exists_653 h0 h1 h2 h3 h4
  · exact exists_654 h0 h1 h2 h3 h4
  · exact exists_655 h0 h1 h2 h3 h4
  · exact exists_656 h0 h1 h2 h3 h4
  · exact exists_657 h0 h1 h2 h3 h4
  · exact exists_658 h0 h1 h2 h3 h4
  · exact exists_659 h0 h1 h2 h3 h4
  · exact exists_660 h0 h1 h2 h3 h4
  · exact exists_661 h0 h1 h2 h3 h4
  · exact exists_662 h0 h1 h2 h3 h4
  · exact exists_663 h0 h1 h2 h3 h4
  · exact exists_664 h0 h1 h2 h3 h4
  · exact exists_665 h0 h1 h2 h3 h4
  · exact exists_666 h0 h1 h2 h3 h4
  · exact exists_667 h0 h1 h2 h3 h4
  · exact exists_668 h0 h1 h2 h3 h4
  · exact exists_669 h0 h1 h2 h3 h4
  · exact exists_670 h0 h1 h2 h3 h4
  · exact exists_671 h0 h1 h2 h3 h4
  · exact exists_672 h0 h1 h2 h3 h4
  · exact exists_673 h0 h1 h2 h3 h4
  · exact exists_674 h0 h1 h2 h3 h4
  · exact exists_675 h0 h1 h2 h3 h4
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_676 h0 h1 h2 h3 h4
  · exact exists_677 h0 h1 h2 h3 h4
  · exact exists_678 h0 h1 h2 h3 h4
  · exact exists_679 h0 h1 h2 h3 h4
  · exact exists_680 h0 h1 h2 h3 h4
  · exact exists_681 h0 h1 h2 h3 h4
  · exact exists_682 h0 h1 h2 h3 h4
  · exact exists_683 h0 h1 h2 h3 h4
  · exact exists_684 h0 h1 h2 h3 h4
  · exact exists_685 h0 h1 h2 h3 h4
  · exact exists_686 h0 h1 h2 h3 h4
  · exact exists_687 h0 h1 h2 h3 h4
  · exact exists_688 h0 h1 h2 h3 h4
  · exact exists_689 h0 h1 h2 h3 h4
  · exact exists_690 h0 h1 h2 h3 h4
  · exact exists_691 h0 h1 h2 h3 h4
  · exact exists_692 h0 h1 h2 h3 h4
  · exact exists_693 h0 h1 h2 h3 h4
  · exact exists_694 h0 h1 h2 h3 h4
  · exact exists_695 h0 h1 h2 h3 h4
  · exact exists_696 h0 h1 h2 h3 h4
  · exact exists_697 h0 h1 h2 h3 h4
  · exact exists_698 h0 h1 h2 h3 h4
  · exact exists_699 h0 h1 h2 h3 h4
  · exact exists_700 h0 h1 h2 h3 h4
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_701 h0 h1 h2 h3 h4
  · exact exists_702 h0 h1 h2 h3 h4
  · exact exists_703 h0 h1 h2 h3 h4
  · exact exists_704 h0 h1 h2 h3 h4
  · exact exists_705 h0 h1 h2 h3 h4
  · exact exists_706 h0 h1 h2 h3 h4
  · exact exists_707 h0 h1 h2 h3 h4
  · exact exists_708 h0 h1 h2 h3 h4
  · exact exists_709 h0 h1 h2 h3 h4
  · exact exists_710 h0 h1 h2 h3 h4
  · exact exists_711 h0 h1 h2 h3 h4
  · exact exists_712 h0 h1 h2 h3 h4
  · exact exists_713 h0 h1 h2 h3 h4
  · exact exists_714 h0 h1 h2 h3 h4
  · exact exists_715 h0 h1 h2 h3 h4
  · exact exists_716 h0 h1 h2 h3 h4
  · exact exists_717 h0 h1 h2 h3 h4
  · exact exists_718 h0 h1 h2 h3 h4
  · exact exists_719 h0 h1 h2 h3 h4
  · exact exists_720 h0 h1 h2 h3 h4
  · exact exists_721 h0 h1 h2 h3 h4
  · exact exists_722 h0 h1 h2 h3 h4
  · exact exists_723 h0 h1 h2 h3 h4
  · exact exists_724 h0 h1 h2 h3 h4
  · exact exists_725 h0 h1 h2 h3 h4
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_726 h0 h1 h2 h3 h4
  · exact exists_727 h0 h1 h2 h3 h4
  · exact exists_728 h0 h1 h2 h3 h4
  · exact exists_729 h0 h1 h2 h3 h4
  · exact exists_730 h0 h1 h2 h3 h4
  · exact exists_731 h0 h1 h2 h3 h4
  · exact exists_732 h0 h1 h2 h3 h4
  · exact exists_733 h0 h1 h2 h3 h4
  · exact exists_734 h0 h1 h2 h3 h4
  · exact exists_735 h0 h1 h2 h3 h4
  · exact exists_736 h0 h1 h2 h3 h4
  · exact exists_737 h0 h1 h2 h3 h4
  · exact exists_738 h0 h1 h2 h3 h4
  · exact exists_739 h0 h1 h2 h3 h4
  · exact exists_740 h0 h1 h2 h3 h4
  · exact exists_741 h0 h1 h2 h3 h4
  · exact exists_742 h0 h1 h2 h3 h4
  · exact exists_743 h0 h1 h2 h3 h4
  · exact exists_744 h0 h1 h2 h3 h4
  · exact exists_745 h0 h1 h2 h3 h4
  · exact exists_746 h0 h1 h2 h3 h4
  · exact exists_747 h0 h1 h2 h3 h4
  · exact exists_748 h0 h1 h2 h3 h4
  · exact exists_749 h0 h1 h2 h3 h4
  · exact exists_750 h0 h1 h2 h3 h4

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1 h2 h3 h4
  exact block_726_750 n h726 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 750 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1 a2 a3 a4
  · exact h2 n (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
