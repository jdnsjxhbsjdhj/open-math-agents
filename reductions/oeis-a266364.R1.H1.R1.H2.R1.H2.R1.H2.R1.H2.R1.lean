import OMAReductions.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (hpos : 0 < 601) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 601)) (h69984 : 601 % 69984 ≠ 0) (h64 : 601 % 64 ≠ 0) (h22a : 601 % 22 ≠ 1) (h22b : 601 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (601:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hpos : 0 < 602) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 602)) (h69984 : 602 % 69984 ≠ 0) (h64 : 602 % 64 ≠ 0) (h22a : 602 % 22 ≠ 1) (h22b : 602 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (602:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hpos : 0 < 603) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 603)) (h69984 : 603 % 69984 ≠ 0) (h64 : 603 % 64 ≠ 0) (h22a : 603 % 22 ≠ 1) (h22b : 603 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (603:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hpos : 0 < 604) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 604)) (h69984 : 604 % 69984 ≠ 0) (h64 : 604 % 64 ≠ 0) (h22a : 604 % 22 ≠ 1) (h22b : 604 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (604:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hpos : 0 < 605) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 605)) (h69984 : 605 % 69984 ≠ 0) (h64 : 605 % 64 ≠ 0) (h22a : 605 % 22 ≠ 1) (h22b : 605 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (605:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨86, 20, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hpos : 0 < 606) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 606)) (h69984 : 606 % 69984 ≠ 0) (h64 : 606 % 64 ≠ 0) (h22a : 606 % 22 ≠ 1) (h22b : 606 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (606:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hpos : 0 < 607) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 607)) (h69984 : 607 % 69984 ≠ 0) (h64 : 607 % 64 ≠ 0) (h22a : 607 % 22 ≠ 1) (h22b : 607 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (607:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hpos : 0 < 608) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 608)) (h69984 : 608 % 69984 ≠ 0) (h64 : 608 % 64 ≠ 0) (h22a : 608 % 22 ≠ 1) (h22b : 608 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (608:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (hpos : 0 < 609) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 609)) (h69984 : 609 % 69984 ≠ 0) (h64 : 609 % 64 ≠ 0) (h22a : 609 % 22 ≠ 1) (h22b : 609 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (609:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hpos : 0 < 610) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 610)) (h69984 : 610 % 69984 ≠ 0) (h64 : 610 % 64 ≠ 0) (h22a : 610 % 22 ≠ 1) (h22b : 610 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (610:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hpos : 0 < 611) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 611)) (h69984 : 611 % 69984 ≠ 0) (h64 : 611 % 64 ≠ 0) (h22a : 611 % 22 ≠ 1) (h22b : 611 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (611:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨93, 19, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hpos : 0 < 612) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 612)) (h69984 : 612 % 69984 ≠ 0) (h64 : 612 % 64 ≠ 0) (h22a : 612 % 22 ≠ 1) (h22b : 612 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (612:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hpos : 0 < 613) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 613)) (h69984 : 613 % 69984 ≠ 0) (h64 : 613 % 64 ≠ 0) (h22a : 613 % 22 ≠ 1) (h22b : 613 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (613:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_614 (hpos : 0 < 614) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 614)) (h69984 : 614 % 69984 ≠ 0) (h64 : 614 % 64 ≠ 0) (h22a : 614 % 22 ≠ 1) (h22b : 614 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (614:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hpos : 0 < 615) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 615)) (h69984 : 615 % 69984 ≠ 0) (h64 : 615 % 64 ≠ 0) (h22a : 615 % 22 ≠ 1) (h22b : 615 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (615:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hpos : 0 < 616) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 616)) (h69984 : 616 % 69984 ≠ 0) (h64 : 616 % 64 ≠ 0) (h22a : 616 % 22 ≠ 1) (h22b : 616 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (616:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hpos : 0 < 617) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 617)) (h69984 : 617 % 69984 ≠ 0) (h64 : 617 % 64 ≠ 0) (h22a : 617 % 22 ≠ 1) (h22b : 617 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (617:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_618 (hpos : 0 < 618) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 618)) (h69984 : 618 % 69984 ≠ 0) (h64 : 618 % 64 ≠ 0) (h22a : 618 % 22 ≠ 1) (h22b : 618 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (618:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hpos : 0 < 619) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 619)) (h69984 : 619 % 69984 ≠ 0) (h64 : 619 % 64 ≠ 0) (h22a : 619 % 22 ≠ 1) (h22b : 619 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (619:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨79, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hpos : 0 < 620) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 620)) (h69984 : 620 % 69984 ≠ 0) (h64 : 620 % 64 ≠ 0) (h22a : 620 % 22 ≠ 1) (h22b : 620 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (620:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨86, 20, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (hpos : 0 < 621) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 621)) (h69984 : 621 % 69984 ≠ 0) (h64 : 621 % 64 ≠ 0) (h22a : 621 % 22 ≠ 1) (h22b : 621 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (621:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hpos : 0 < 622) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 622)) (h69984 : 622 % 69984 ≠ 0) (h64 : 622 % 64 ≠ 0) (h22a : 622 % 22 ≠ 1) (h22b : 622 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (622:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hpos : 0 < 623) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 623)) (h69984 : 623 % 69984 ≠ 0) (h64 : 623 % 64 ≠ 0) (h22a : 623 % 22 ≠ 1) (h22b : 623 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (623:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 12, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hpos : 0 < 624) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 624)) (h69984 : 624 % 69984 ≠ 0) (h64 : 624 % 64 ≠ 0) (h22a : 624 % 22 ≠ 1) (h22b : 624 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (624:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (hpos : 0 < 625) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 625)) (h69984 : 625 % 69984 ≠ 0) (h64 : 625 % 64 ≠ 0) (h22a : 625 % 22 ≠ 1) (h22b : 625 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (625:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hpos : 0 < 626) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 626)) (h69984 : 626 % 69984 ≠ 0) (h64 : 626 % 64 ≠ 0) (h22a : 626 % 22 ≠ 1) (h22b : 626 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (626:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hpos : 0 < 627) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 627)) (h69984 : 627 % 69984 ≠ 0) (h64 : 627 % 64 ≠ 0) (h22a : 627 % 22 ≠ 1) (h22b : 627 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (627:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hpos : 0 < 628) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 628)) (h69984 : 628 % 69984 ≠ 0) (h64 : 628 % 64 ≠ 0) (h22a : 628 % 22 ≠ 1) (h22b : 628 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (628:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hpos : 0 < 629) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 629)) (h69984 : 629 % 69984 ≠ 0) (h64 : 629 % 64 ≠ 0) (h22a : 629 % 22 ≠ 1) (h22b : 629 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (629:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hpos : 0 < 630) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 630)) (h69984 : 630 % 69984 ≠ 0) (h64 : 630 % 64 ≠ 0) (h22a : 630 % 22 ≠ 1) (h22b : 630 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (630:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hpos : 0 < 631) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 631)) (h69984 : 631 % 69984 ≠ 0) (h64 : 631 % 64 ≠ 0) (h22a : 631 % 22 ≠ 1) (h22b : 631 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (631:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hpos : 0 < 632) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 632)) (h69984 : 632 % 69984 ≠ 0) (h64 : 632 % 64 ≠ 0) (h22a : 632 % 22 ≠ 1) (h22b : 632 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (632:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hpos : 0 < 633) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 633)) (h69984 : 633 % 69984 ≠ 0) (h64 : 633 % 64 ≠ 0) (h22a : 633 % 22 ≠ 1) (h22b : 633 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (633:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨77, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hpos : 0 < 634) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 634)) (h69984 : 634 % 69984 ≠ 0) (h64 : 634 % 64 ≠ 0) (h22a : 634 % 22 ≠ 1) (h22b : 634 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (634:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨79, 19, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hpos : 0 < 635) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 635)) (h69984 : 635 % 69984 ≠ 0) (h64 : 635 % 64 ≠ 0) (h22a : 635 % 22 ≠ 1) (h22b : 635 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (635:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_636 (hpos : 0 < 636) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 636)) (h69984 : 636 % 69984 ≠ 0) (h64 : 636 % 64 ≠ 0) (h22a : 636 % 22 ≠ 1) (h22b : 636 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (636:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hpos : 0 < 637) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 637)) (h69984 : 637 % 69984 ≠ 0) (h64 : 637 % 64 ≠ 0) (h22a : 637 % 22 ≠ 1) (h22b : 637 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (637:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hpos : 0 < 638) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 638)) (h69984 : 638 % 69984 ≠ 0) (h64 : 638 % 64 ≠ 0) (h22a : 638 % 22 ≠ 1) (h22b : 638 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (638:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hpos : 0 < 639) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 639)) (h69984 : 639 % 69984 ≠ 0) (h64 : 639 % 64 ≠ 0) (h22a : 639 % 22 ≠ 1) (h22b : 639 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (639:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_640 (hpos : 0 < 640) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 640)) (h69984 : 640 % 69984 ≠ 0) (h64 : 640 % 64 ≠ 0) (h22a : 640 % 22 ≠ 1) (h22b : 640 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (640:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_641 (hpos : 0 < 641) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 641)) (h69984 : 641 % 69984 ≠ 0) (h64 : 641 % 64 ≠ 0) (h22a : 641 % 22 ≠ 1) (h22b : 641 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (641:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hpos : 0 < 642) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 642)) (h69984 : 642 % 69984 ≠ 0) (h64 : 642 % 64 ≠ 0) (h22a : 642 % 22 ≠ 1) (h22b : 642 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (642:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hpos : 0 < 643) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 643)) (h69984 : 643 % 69984 ≠ 0) (h64 : 643 % 64 ≠ 0) (h22a : 643 % 22 ≠ 1) (h22b : 643 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (643:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hpos : 0 < 644) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 644)) (h69984 : 644 % 69984 ≠ 0) (h64 : 644 % 64 ≠ 0) (h22a : 644 % 22 ≠ 1) (h22b : 644 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (644:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hpos : 0 < 645) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 645)) (h69984 : 645 % 69984 ≠ 0) (h64 : 645 % 64 ≠ 0) (h22a : 645 % 22 ≠ 1) (h22b : 645 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (645:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hpos : 0 < 646) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 646)) (h69984 : 646 % 69984 ≠ 0) (h64 : 646 % 64 ≠ 0) (h22a : 646 % 22 ≠ 1) (h22b : 646 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (646:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7799, 391, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hpos : 0 < 647) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 647)) (h69984 : 647 % 69984 ≠ 0) (h64 : 647 % 64 ≠ 0) (h22a : 647 % 22 ≠ 1) (h22b : 647 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (647:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hpos : 0 < 648) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 648)) (h69984 : 648 % 69984 ≠ 0) (h64 : 648 % 64 ≠ 0) (h22a : 648 % 22 ≠ 1) (h22b : 648 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (648:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hpos : 0 < 649) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 649)) (h69984 : 649 % 69984 ≠ 0) (h64 : 649 % 64 ≠ 0) (h22a : 649 % 22 ≠ 1) (h22b : 649 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (649:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hpos : 0 < 650) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 650)) (h69984 : 650 % 69984 ≠ 0) (h64 : 650 % 64 ≠ 0) (h22a : 650 % 22 ≠ 1) (h22b : 650 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (650:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (hpos : 0 < 651) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 651)) (h69984 : 651 % 69984 ≠ 0) (h64 : 651 % 64 ≠ 0) (h22a : 651 % 22 ≠ 1) (h22b : 651 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (651:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hpos : 0 < 652) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 652)) (h69984 : 652 % 69984 ≠ 0) (h64 : 652 % 64 ≠ 0) (h22a : 652 % 22 ≠ 1) (h22b : 652 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (652:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (hpos : 0 < 653) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 653)) (h69984 : 653 % 69984 ≠ 0) (h64 : 653 % 64 ≠ 0) (h22a : 653 % 22 ≠ 1) (h22b : 653 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (653:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hpos : 0 < 654) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 654)) (h69984 : 654 % 69984 ≠ 0) (h64 : 654 % 64 ≠ 0) (h22a : 654 % 22 ≠ 1) (h22b : 654 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (654:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨513, 47, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (hpos : 0 < 655) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 655)) (h69984 : 655 % 69984 ≠ 0) (h64 : 655 % 64 ≠ 0) (h22a : 655 % 22 ≠ 1) (h22b : 655 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (655:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hpos : 0 < 656) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 656)) (h69984 : 656 % 69984 ≠ 0) (h64 : 656 % 64 ≠ 0) (h22a : 656 % 22 ≠ 1) (h22b : 656 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (656:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (hpos : 0 < 657) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 657)) (h69984 : 657 % 69984 ≠ 0) (h64 : 657 % 64 ≠ 0) (h22a : 657 % 22 ≠ 1) (h22b : 657 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (657:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_658 (hpos : 0 < 658) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 658)) (h69984 : 658 % 69984 ≠ 0) (h64 : 658 % 64 ≠ 0) (h22a : 658 % 22 ≠ 1) (h22b : 658 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (658:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨90, 13, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hpos : 0 < 659) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 659)) (h69984 : 659 % 69984 ≠ 0) (h64 : 659 % 64 ≠ 0) (h22a : 659 % 22 ≠ 1) (h22b : 659 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (659:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨77, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hpos : 0 < 660) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 660)) (h69984 : 660 % 69984 ≠ 0) (h64 : 660 % 64 ≠ 0) (h22a : 660 % 22 ≠ 1) (h22b : 660 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (660:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hpos : 0 < 661) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 661)) (h69984 : 661 % 69984 ≠ 0) (h64 : 661 % 64 ≠ 0) (h22a : 661 % 22 ≠ 1) (h22b : 661 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (661:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_662 (hpos : 0 < 662) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 662)) (h69984 : 662 % 69984 ≠ 0) (h64 : 662 % 64 ≠ 0) (h22a : 662 % 22 ≠ 1) (h22b : 662 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (662:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨590, 41, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hpos : 0 < 663) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 663)) (h69984 : 663 % 69984 ≠ 0) (h64 : 663 % 64 ≠ 0) (h22a : 663 % 22 ≠ 1) (h22b : 663 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (663:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨79, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hpos : 0 < 664) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 664)) (h69984 : 664 % 69984 ≠ 0) (h64 : 664 % 64 ≠ 0) (h22a : 664 % 22 ≠ 1) (h22b : 664 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (664:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (hpos : 0 < 665) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 665)) (h69984 : 665 % 69984 ≠ 0) (h64 : 665 % 64 ≠ 0) (h22a : 665 % 22 ≠ 1) (h22b : 665 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (665:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨52, 14, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hpos : 0 < 666) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 666)) (h69984 : 666 % 69984 ≠ 0) (h64 : 666 % 64 ≠ 0) (h22a : 666 % 22 ≠ 1) (h22b : 666 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (666:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hpos : 0 < 667) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 667)) (h69984 : 667 % 69984 ≠ 0) (h64 : 667 % 64 ≠ 0) (h22a : 667 % 22 ≠ 1) (h22b : 667 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (667:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨85, 11, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hpos : 0 < 668) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 668)) (h69984 : 668 % 69984 ≠ 0) (h64 : 668 % 64 ≠ 0) (h22a : 668 % 22 ≠ 1) (h22b : 668 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (668:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hpos : 0 < 669) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 669)) (h69984 : 669 % 69984 ≠ 0) (h64 : 669 % 64 ≠ 0) (h22a : 669 % 22 ≠ 1) (h22b : 669 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (669:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hpos : 0 < 670) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 670)) (h69984 : 670 % 69984 ≠ 0) (h64 : 670 % 64 ≠ 0) (h22a : 670 % 22 ≠ 1) (h22b : 670 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (670:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨96, 21, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (hpos : 0 < 671) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 671)) (h69984 : 671 % 69984 ≠ 0) (h64 : 671 % 64 ≠ 0) (h22a : 671 % 22 ≠ 1) (h22b : 671 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (671:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hpos : 0 < 672) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 672)) (h69984 : 672 % 69984 ≠ 0) (h64 : 672 % 64 ≠ 0) (h22a : 672 % 22 ≠ 1) (h22b : 672 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (672:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (hpos : 0 < 673) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 673)) (h69984 : 673 % 69984 ≠ 0) (h64 : 673 % 64 ≠ 0) (h22a : 673 % 22 ≠ 1) (h22b : 673 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (673:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hpos : 0 < 674) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 674)) (h69984 : 674 % 69984 ≠ 0) (h64 : 674 % 64 ≠ 0) (h22a : 674 % 22 ≠ 1) (h22b : 674 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (674:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨154, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hpos : 0 < 675) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 675)) (h69984 : 675 % 69984 ≠ 0) (h64 : 675 % 64 ≠ 0) (h22a : 675 % 22 ≠ 1) (h22b : 675 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (675:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨152, 27, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hpos : 0 < 676) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 676)) (h69984 : 676 % 69984 ≠ 0) (h64 : 676 % 64 ≠ 0) (h22a : 676 % 22 ≠ 1) (h22b : 676 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (676:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 14, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (hpos : 0 < 677) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 677)) (h69984 : 677 % 69984 ≠ 0) (h64 : 677 % 64 ≠ 0) (h22a : 677 % 22 ≠ 1) (h22b : 677 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (677:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hpos : 0 < 678) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 678)) (h69984 : 678 % 69984 ≠ 0) (h64 : 678 % 64 ≠ 0) (h22a : 678 % 22 ≠ 1) (h22b : 678 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (678:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hpos : 0 < 679) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 679)) (h69984 : 679 % 69984 ≠ 0) (h64 : 679 % 64 ≠ 0) (h22a : 679 % 22 ≠ 1) (h22b : 679 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (679:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_680 (hpos : 0 < 680) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 680)) (h69984 : 680 % 69984 ≠ 0) (h64 : 680 % 64 ≠ 0) (h22a : 680 % 22 ≠ 1) (h22b : 680 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (680:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hpos : 0 < 681) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 681)) (h69984 : 681 % 69984 ≠ 0) (h64 : 681 % 64 ≠ 0) (h22a : 681 % 22 ≠ 1) (h22b : 681 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (681:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hpos : 0 < 682) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 682)) (h69984 : 682 % 69984 ≠ 0) (h64 : 682 % 64 ≠ 0) (h22a : 682 % 22 ≠ 1) (h22b : 682 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (682:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨172, 25, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (hpos : 0 < 683) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 683)) (h69984 : 683 % 69984 ≠ 0) (h64 : 683 % 64 ≠ 0) (h22a : 683 % 22 ≠ 1) (h22b : 683 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (683:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_684 (hpos : 0 < 684) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 684)) (h69984 : 684 % 69984 ≠ 0) (h64 : 684 % 64 ≠ 0) (h22a : 684 % 22 ≠ 1) (h22b : 684 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (684:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (hpos : 0 < 685) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 685)) (h69984 : 685 % 69984 ≠ 0) (h64 : 685 % 64 ≠ 0) (h22a : 685 % 22 ≠ 1) (h22b : 685 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (685:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hpos : 0 < 686) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 686)) (h69984 : 686 % 69984 ≠ 0) (h64 : 686 % 64 ≠ 0) (h22a : 686 % 22 ≠ 1) (h22b : 686 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (686:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hpos : 0 < 687) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 687)) (h69984 : 687 % 69984 ≠ 0) (h64 : 687 % 64 ≠ 0) (h22a : 687 % 22 ≠ 1) (h22b : 687 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (687:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hpos : 0 < 688) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 688)) (h69984 : 688 % 69984 ≠ 0) (h64 : 688 % 64 ≠ 0) (h22a : 688 % 22 ≠ 1) (h22b : 688 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (688:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (hpos : 0 < 689) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 689)) (h69984 : 689 % 69984 ≠ 0) (h64 : 689 % 64 ≠ 0) (h22a : 689 % 22 ≠ 1) (h22b : 689 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (689:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hpos : 0 < 690) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 690)) (h69984 : 690 % 69984 ≠ 0) (h64 : 690 % 64 ≠ 0) (h22a : 690 % 22 ≠ 1) (h22b : 690 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (690:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨649, 75, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hpos : 0 < 691) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 691)) (h69984 : 691 % 69984 ≠ 0) (h64 : 691 % 64 ≠ 0) (h22a : 691 % 22 ≠ 1) (h22b : 691 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (691:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hpos : 0 < 692) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 692)) (h69984 : 692 % 69984 ≠ 0) (h64 : 692 % 64 ≠ 0) (h22a : 692 % 22 ≠ 1) (h22b : 692 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (692:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hpos : 0 < 693) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 693)) (h69984 : 693 % 69984 ≠ 0) (h64 : 693 % 64 ≠ 0) (h22a : 693 % 22 ≠ 1) (h22b : 693 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (693:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨78, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hpos : 0 < 694) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 694)) (h69984 : 694 % 69984 ≠ 0) (h64 : 694 % 64 ≠ 0) (h22a : 694 % 22 ≠ 1) (h22b : 694 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (694:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hpos : 0 < 695) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 695)) (h69984 : 695 % 69984 ≠ 0) (h64 : 695 % 64 ≠ 0) (h22a : 695 % 22 ≠ 1) (h22b : 695 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (695:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨206, 35, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hpos : 0 < 696) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 696)) (h69984 : 696 % 69984 ≠ 0) (h64 : 696 % 64 ≠ 0) (h22a : 696 % 22 ≠ 1) (h22b : 696 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (696:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (hpos : 0 < 697) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 697)) (h69984 : 697 % 69984 ≠ 0) (h64 : 697 % 64 ≠ 0) (h22a : 697 % 22 ≠ 1) (h22b : 697 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (697:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hpos : 0 < 698) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 698)) (h69984 : 698 % 69984 ≠ 0) (h64 : 698 % 64 ≠ 0) (h22a : 698 % 22 ≠ 1) (h22b : 698 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (698:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hpos : 0 < 699) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 699)) (h69984 : 699 % 69984 ≠ 0) (h64 : 699 % 64 ≠ 0) (h22a : 699 % 22 ≠ 1) (h22b : 699 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (699:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨79, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hpos : 0 < 700) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 700)) (h69984 : 700 % 69984 ≠ 0) (h64 : 700 % 64 ≠ 0) (h22a : 700 % 22 ≠ 1) (h22b : 700 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (700:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨258, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hpos : 0 < 701) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 701)) (h69984 : 701 % 69984 ≠ 0) (h64 : 701 % 64 ≠ 0) (h22a : 701 % 22 ≠ 1) (h22b : 701 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (701:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_702 (hpos : 0 < 702) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 702)) (h69984 : 702 % 69984 ≠ 0) (h64 : 702 % 64 ≠ 0) (h22a : 702 % 22 ≠ 1) (h22b : 702 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (702:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨63, 15, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hpos : 0 < 703) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 703)) (h69984 : 703 % 69984 ≠ 0) (h64 : 703 % 64 ≠ 0) (h22a : 703 % 22 ≠ 1) (h22b : 703 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (703:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨101, 22, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hpos : 0 < 704) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 704)) (h69984 : 704 % 69984 ≠ 0) (h64 : 704 % 64 ≠ 0) (h22a : 704 % 22 ≠ 1) (h22b : 704 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (704:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_705 (hpos : 0 < 705) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 705)) (h69984 : 705 % 69984 ≠ 0) (h64 : 705 % 64 ≠ 0) (h22a : 705 % 22 ≠ 1) (h22b : 705 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (705:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_706 (hpos : 0 < 706) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 706)) (h69984 : 706 % 69984 ≠ 0) (h64 : 706 % 64 ≠ 0) (h22a : 706 % 22 ≠ 1) (h22b : 706 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (706:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hpos : 0 < 707) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 707)) (h69984 : 707 % 69984 ≠ 0) (h64 : 707 % 64 ≠ 0) (h22a : 707 % 22 ≠ 1) (h22b : 707 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (707:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hpos : 0 < 708) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 708)) (h69984 : 708 % 69984 ≠ 0) (h64 : 708 % 64 ≠ 0) (h22a : 708 % 22 ≠ 1) (h22b : 708 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (708:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨106, 22, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hpos : 0 < 709) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 709)) (h69984 : 709 % 69984 ≠ 0) (h64 : 709 % 64 ≠ 0) (h22a : 709 % 22 ≠ 1) (h22b : 709 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (709:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hpos : 0 < 710) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 710)) (h69984 : 710 % 69984 ≠ 0) (h64 : 710 % 64 ≠ 0) (h22a : 710 % 22 ≠ 1) (h22b : 710 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (710:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (hpos : 0 < 711) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 711)) (h69984 : 711 % 69984 ≠ 0) (h64 : 711 % 64 ≠ 0) (h22a : 711 % 22 ≠ 1) (h22b : 711 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (711:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨99, 8, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hpos : 0 < 712) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 712)) (h69984 : 712 % 69984 ≠ 0) (h64 : 712 % 64 ≠ 0) (h22a : 712 % 22 ≠ 1) (h22b : 712 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (712:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (hpos : 0 < 713) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 713)) (h69984 : 713 % 69984 ≠ 0) (h64 : 713 % 64 ≠ 0) (h22a : 713 % 22 ≠ 1) (h22b : 713 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (713:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨181, 17, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hpos : 0 < 714) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 714)) (h69984 : 714 % 69984 ≠ 0) (h64 : 714 % 64 ≠ 0) (h22a : 714 % 22 ≠ 1) (h22b : 714 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (714:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hpos : 0 < 715) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 715)) (h69984 : 715 % 69984 ≠ 0) (h64 : 715 % 64 ≠ 0) (h22a : 715 % 22 ≠ 1) (h22b : 715 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (715:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (hpos : 0 < 716) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 716)) (h69984 : 716 % 69984 ≠ 0) (h64 : 716 % 64 ≠ 0) (h22a : 716 % 22 ≠ 1) (h22b : 716 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (716:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨97, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hpos : 0 < 717) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 717)) (h69984 : 717 % 69984 ≠ 0) (h64 : 717 % 64 ≠ 0) (h22a : 717 % 22 ≠ 1) (h22b : 717 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (717:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨146, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hpos : 0 < 718) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 718)) (h69984 : 718 % 69984 ≠ 0) (h64 : 718 % 64 ≠ 0) (h22a : 718 % 22 ≠ 1) (h22b : 718 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (718:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hpos : 0 < 719) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 719)) (h69984 : 719 % 69984 ≠ 0) (h64 : 719 % 64 ≠ 0) (h22a : 719 % 22 ≠ 1) (h22b : 719 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (719:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hpos : 0 < 720) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 720)) (h69984 : 720 % 69984 ≠ 0) (h64 : 720 % 64 ≠ 0) (h22a : 720 % 22 ≠ 1) (h22b : 720 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (720:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (hpos : 0 < 721) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 721)) (h69984 : 721 % 69984 ≠ 0) (h64 : 721 % 64 ≠ 0) (h22a : 721 % 22 ≠ 1) (h22b : 721 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (721:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hpos : 0 < 722) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 722)) (h69984 : 722 % 69984 ≠ 0) (h64 : 722 % 64 ≠ 0) (h22a : 722 % 22 ≠ 1) (h22b : 722 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (722:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hpos : 0 < 723) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 723)) (h69984 : 723 % 69984 ≠ 0) (h64 : 723 % 64 ≠ 0) (h22a : 723 % 22 ≠ 1) (h22b : 723 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (723:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_724 (hpos : 0 < 724) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 724)) (h69984 : 724 % 69984 ≠ 0) (h64 : 724 % 64 ≠ 0) (h22a : 724 % 22 ≠ 1) (h22b : 724 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (724:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10790, 487, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hpos : 0 < 725) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 725)) (h69984 : 725 % 69984 ≠ 0) (h64 : 725 % 64 ≠ 0) (h22a : 725 % 22 ≠ 1) (h22b : 725 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (725:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hpos : 0 < 726) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 726)) (h69984 : 726 % 69984 ≠ 0) (h64 : 726 % 64 ≠ 0) (h22a : 726 % 22 ≠ 1) (h22b : 726 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (726:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (hpos : 0 < 727) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 727)) (h69984 : 727 % 69984 ≠ 0) (h64 : 727 % 64 ≠ 0) (h22a : 727 % 22 ≠ 1) (h22b : 727 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (727:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_728 (hpos : 0 < 728) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 728)) (h69984 : 728 % 69984 ≠ 0) (h64 : 728 % 64 ≠ 0) (h22a : 728 % 22 ≠ 1) (h22b : 728 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (728:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hpos : 0 < 729) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 729)) (h69984 : 729 % 69984 ≠ 0) (h64 : 729 % 64 ≠ 0) (h22a : 729 % 22 ≠ 1) (h22b : 729 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (729:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hpos : 0 < 730) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 730)) (h69984 : 730 % 69984 ≠ 0) (h64 : 730 % 64 ≠ 0) (h22a : 730 % 22 ≠ 1) (h22b : 730 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (730:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨127, 19, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hpos : 0 < 731) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 731)) (h69984 : 731 % 69984 ≠ 0) (h64 : 731 % 64 ≠ 0) (h22a : 731 % 22 ≠ 1) (h22b : 731 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (731:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hpos : 0 < 732) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 732)) (h69984 : 732 % 69984 ≠ 0) (h64 : 732 % 64 ≠ 0) (h22a : 732 % 22 ≠ 1) (h22b : 732 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (732:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hpos : 0 < 733) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 733)) (h69984 : 733 % 69984 ≠ 0) (h64 : 733 % 64 ≠ 0) (h22a : 733 % 22 ≠ 1) (h22b : 733 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (733:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hpos : 0 < 734) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 734)) (h69984 : 734 % 69984 ≠ 0) (h64 : 734 % 64 ≠ 0) (h22a : 734 % 22 ≠ 1) (h22b : 734 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (734:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hpos : 0 < 735) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 735)) (h69984 : 735 % 69984 ≠ 0) (h64 : 735 % 64 ≠ 0) (h22a : 735 % 22 ≠ 1) (h22b : 735 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (735:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hpos : 0 < 736) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 736)) (h69984 : 736 % 69984 ≠ 0) (h64 : 736 % 64 ≠ 0) (h22a : 736 % 22 ≠ 1) (h22b : 736 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (736:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (hpos : 0 < 737) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 737)) (h69984 : 737 % 69984 ≠ 0) (h64 : 737 % 64 ≠ 0) (h22a : 737 % 22 ≠ 1) (h22b : 737 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (737:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hpos : 0 < 738) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 738)) (h69984 : 738 % 69984 ≠ 0) (h64 : 738 % 64 ≠ 0) (h22a : 738 % 22 ≠ 1) (h22b : 738 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (738:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨730, 13, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hpos : 0 < 739) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 739)) (h69984 : 739 % 69984 ≠ 0) (h64 : 739 % 64 ≠ 0) (h22a : 739 % 22 ≠ 1) (h22b : 739 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (739:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hpos : 0 < 740) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 740)) (h69984 : 740 % 69984 ≠ 0) (h64 : 740 % 64 ≠ 0) (h22a : 740 % 22 ≠ 1) (h22b : 740 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (740:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hpos : 0 < 741) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 741)) (h69984 : 741 % 69984 ≠ 0) (h64 : 741 % 64 ≠ 0) (h22a : 741 % 22 ≠ 1) (h22b : 741 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (741:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hpos : 0 < 742) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 742)) (h69984 : 742 % 69984 ≠ 0) (h64 : 742 % 64 ≠ 0) (h22a : 742 % 22 ≠ 1) (h22b : 742 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (742:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨122, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hpos : 0 < 743) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 743)) (h69984 : 743 % 69984 ≠ 0) (h64 : 743 % 64 ≠ 0) (h22a : 743 % 22 ≠ 1) (h22b : 743 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (743:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hpos : 0 < 744) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 744)) (h69984 : 744 % 69984 ≠ 0) (h64 : 744 % 64 ≠ 0) (h22a : 744 % 22 ≠ 1) (h22b : 744 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (744:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (hpos : 0 < 745) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 745)) (h69984 : 745 % 69984 ≠ 0) (h64 : 745 % 64 ≠ 0) (h22a : 745 % 22 ≠ 1) (h22b : 745 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (745:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_746 (hpos : 0 < 746) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 746)) (h69984 : 746 % 69984 ≠ 0) (h64 : 746 % 64 ≠ 0) (h22a : 746 % 22 ≠ 1) (h22b : 746 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (746:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hpos : 0 < 747) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 747)) (h69984 : 747 % 69984 ≠ 0) (h64 : 747 % 64 ≠ 0) (h22a : 747 % 22 ≠ 1) (h22b : 747 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (747:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hpos : 0 < 748) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 748)) (h69984 : 748 % 69984 ≠ 0) (h64 : 748 % 64 ≠ 0) (h22a : 748 % 22 ≠ 1) (h22b : 748 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (748:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 16, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hpos : 0 < 749) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 749)) (h69984 : 749 % 69984 ≠ 0) (h64 : 749 % 64 ≠ 0) (h22a : 749 % 22 ≠ 1) (h22b : 749 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (749:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_750 (hpos : 0 < 750) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 750)) (h69984 : 750 % 69984 ≠ 0) (h64 : 750 % 64 ≠ 0) (h22a : 750 % 22 ≠ 1) (h22b : 750 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (750:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3489, 95, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_601 h0 h1 h2 h3 h4 h5
  · exact exists_602 h0 h1 h2 h3 h4 h5
  · exact exists_603 h0 h1 h2 h3 h4 h5
  · exact exists_604 h0 h1 h2 h3 h4 h5
  · exact exists_605 h0 h1 h2 h3 h4 h5
  · exact exists_606 h0 h1 h2 h3 h4 h5
  · exact exists_607 h0 h1 h2 h3 h4 h5
  · exact exists_608 h0 h1 h2 h3 h4 h5
  · exact exists_609 h0 h1 h2 h3 h4 h5
  · exact exists_610 h0 h1 h2 h3 h4 h5
  · exact exists_611 h0 h1 h2 h3 h4 h5
  · exact exists_612 h0 h1 h2 h3 h4 h5
  · exact exists_613 h0 h1 h2 h3 h4 h5
  · exact exists_614 h0 h1 h2 h3 h4 h5
  · exact exists_615 h0 h1 h2 h3 h4 h5
  · exact exists_616 h0 h1 h2 h3 h4 h5
  · exact exists_617 h0 h1 h2 h3 h4 h5
  · exact exists_618 h0 h1 h2 h3 h4 h5
  · exact exists_619 h0 h1 h2 h3 h4 h5
  · exact exists_620 h0 h1 h2 h3 h4 h5
  · exact exists_621 h0 h1 h2 h3 h4 h5
  · exact exists_622 h0 h1 h2 h3 h4 h5
  · exact exists_623 h0 h1 h2 h3 h4 h5
  · exact exists_624 h0 h1 h2 h3 h4 h5
  · exact exists_625 h0 h1 h2 h3 h4 h5
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_626 h0 h1 h2 h3 h4 h5
  · exact exists_627 h0 h1 h2 h3 h4 h5
  · exact exists_628 h0 h1 h2 h3 h4 h5
  · exact exists_629 h0 h1 h2 h3 h4 h5
  · exact exists_630 h0 h1 h2 h3 h4 h5
  · exact exists_631 h0 h1 h2 h3 h4 h5
  · exact exists_632 h0 h1 h2 h3 h4 h5
  · exact exists_633 h0 h1 h2 h3 h4 h5
  · exact exists_634 h0 h1 h2 h3 h4 h5
  · exact exists_635 h0 h1 h2 h3 h4 h5
  · exact exists_636 h0 h1 h2 h3 h4 h5
  · exact exists_637 h0 h1 h2 h3 h4 h5
  · exact exists_638 h0 h1 h2 h3 h4 h5
  · exact exists_639 h0 h1 h2 h3 h4 h5
  · exact exists_640 h0 h1 h2 h3 h4 h5
  · exact exists_641 h0 h1 h2 h3 h4 h5
  · exact exists_642 h0 h1 h2 h3 h4 h5
  · exact exists_643 h0 h1 h2 h3 h4 h5
  · exact exists_644 h0 h1 h2 h3 h4 h5
  · exact exists_645 h0 h1 h2 h3 h4 h5
  · exact exists_646 h0 h1 h2 h3 h4 h5
  · exact exists_647 h0 h1 h2 h3 h4 h5
  · exact exists_648 h0 h1 h2 h3 h4 h5
  · exact exists_649 h0 h1 h2 h3 h4 h5
  · exact exists_650 h0 h1 h2 h3 h4 h5
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_651 h0 h1 h2 h3 h4 h5
  · exact exists_652 h0 h1 h2 h3 h4 h5
  · exact exists_653 h0 h1 h2 h3 h4 h5
  · exact exists_654 h0 h1 h2 h3 h4 h5
  · exact exists_655 h0 h1 h2 h3 h4 h5
  · exact exists_656 h0 h1 h2 h3 h4 h5
  · exact exists_657 h0 h1 h2 h3 h4 h5
  · exact exists_658 h0 h1 h2 h3 h4 h5
  · exact exists_659 h0 h1 h2 h3 h4 h5
  · exact exists_660 h0 h1 h2 h3 h4 h5
  · exact exists_661 h0 h1 h2 h3 h4 h5
  · exact exists_662 h0 h1 h2 h3 h4 h5
  · exact exists_663 h0 h1 h2 h3 h4 h5
  · exact exists_664 h0 h1 h2 h3 h4 h5
  · exact exists_665 h0 h1 h2 h3 h4 h5
  · exact exists_666 h0 h1 h2 h3 h4 h5
  · exact exists_667 h0 h1 h2 h3 h4 h5
  · exact exists_668 h0 h1 h2 h3 h4 h5
  · exact exists_669 h0 h1 h2 h3 h4 h5
  · exact exists_670 h0 h1 h2 h3 h4 h5
  · exact exists_671 h0 h1 h2 h3 h4 h5
  · exact exists_672 h0 h1 h2 h3 h4 h5
  · exact exists_673 h0 h1 h2 h3 h4 h5
  · exact exists_674 h0 h1 h2 h3 h4 h5
  · exact exists_675 h0 h1 h2 h3 h4 h5
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_676 h0 h1 h2 h3 h4 h5
  · exact exists_677 h0 h1 h2 h3 h4 h5
  · exact exists_678 h0 h1 h2 h3 h4 h5
  · exact exists_679 h0 h1 h2 h3 h4 h5
  · exact exists_680 h0 h1 h2 h3 h4 h5
  · exact exists_681 h0 h1 h2 h3 h4 h5
  · exact exists_682 h0 h1 h2 h3 h4 h5
  · exact exists_683 h0 h1 h2 h3 h4 h5
  · exact exists_684 h0 h1 h2 h3 h4 h5
  · exact exists_685 h0 h1 h2 h3 h4 h5
  · exact exists_686 h0 h1 h2 h3 h4 h5
  · exact exists_687 h0 h1 h2 h3 h4 h5
  · exact exists_688 h0 h1 h2 h3 h4 h5
  · exact exists_689 h0 h1 h2 h3 h4 h5
  · exact exists_690 h0 h1 h2 h3 h4 h5
  · exact exists_691 h0 h1 h2 h3 h4 h5
  · exact exists_692 h0 h1 h2 h3 h4 h5
  · exact exists_693 h0 h1 h2 h3 h4 h5
  · exact exists_694 h0 h1 h2 h3 h4 h5
  · exact exists_695 h0 h1 h2 h3 h4 h5
  · exact exists_696 h0 h1 h2 h3 h4 h5
  · exact exists_697 h0 h1 h2 h3 h4 h5
  · exact exists_698 h0 h1 h2 h3 h4 h5
  · exact exists_699 h0 h1 h2 h3 h4 h5
  · exact exists_700 h0 h1 h2 h3 h4 h5
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_701 h0 h1 h2 h3 h4 h5
  · exact exists_702 h0 h1 h2 h3 h4 h5
  · exact exists_703 h0 h1 h2 h3 h4 h5
  · exact exists_704 h0 h1 h2 h3 h4 h5
  · exact exists_705 h0 h1 h2 h3 h4 h5
  · exact exists_706 h0 h1 h2 h3 h4 h5
  · exact exists_707 h0 h1 h2 h3 h4 h5
  · exact exists_708 h0 h1 h2 h3 h4 h5
  · exact exists_709 h0 h1 h2 h3 h4 h5
  · exact exists_710 h0 h1 h2 h3 h4 h5
  · exact exists_711 h0 h1 h2 h3 h4 h5
  · exact exists_712 h0 h1 h2 h3 h4 h5
  · exact exists_713 h0 h1 h2 h3 h4 h5
  · exact exists_714 h0 h1 h2 h3 h4 h5
  · exact exists_715 h0 h1 h2 h3 h4 h5
  · exact exists_716 h0 h1 h2 h3 h4 h5
  · exact exists_717 h0 h1 h2 h3 h4 h5
  · exact exists_718 h0 h1 h2 h3 h4 h5
  · exact exists_719 h0 h1 h2 h3 h4 h5
  · exact exists_720 h0 h1 h2 h3 h4 h5
  · exact exists_721 h0 h1 h2 h3 h4 h5
  · exact exists_722 h0 h1 h2 h3 h4 h5
  · exact exists_723 h0 h1 h2 h3 h4 h5
  · exact exists_724 h0 h1 h2 h3 h4 h5
  · exact exists_725 h0 h1 h2 h3 h4 h5
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_726 h0 h1 h2 h3 h4 h5
  · exact exists_727 h0 h1 h2 h3 h4 h5
  · exact exists_728 h0 h1 h2 h3 h4 h5
  · exact exists_729 h0 h1 h2 h3 h4 h5
  · exact exists_730 h0 h1 h2 h3 h4 h5
  · exact exists_731 h0 h1 h2 h3 h4 h5
  · exact exists_732 h0 h1 h2 h3 h4 h5
  · exact exists_733 h0 h1 h2 h3 h4 h5
  · exact exists_734 h0 h1 h2 h3 h4 h5
  · exact exists_735 h0 h1 h2 h3 h4 h5
  · exact exists_736 h0 h1 h2 h3 h4 h5
  · exact exists_737 h0 h1 h2 h3 h4 h5
  · exact exists_738 h0 h1 h2 h3 h4 h5
  · exact exists_739 h0 h1 h2 h3 h4 h5
  · exact exists_740 h0 h1 h2 h3 h4 h5
  · exact exists_741 h0 h1 h2 h3 h4 h5
  · exact exists_742 h0 h1 h2 h3 h4 h5
  · exact exists_743 h0 h1 h2 h3 h4 h5
  · exact exists_744 h0 h1 h2 h3 h4 h5
  · exact exists_745 h0 h1 h2 h3 h4 h5
  · exact exists_746 h0 h1 h2 h3 h4 h5
  · exact exists_747 h0 h1 h2 h3 h4 h5
  · exact exists_748 h0 h1 h2 h3 h4 h5
  · exact exists_749 h0 h1 h2 h3 h4 h5
  · exact exists_750 h0 h1 h2 h3 h4 h5

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1 h2 h3 h4 h5
  exact block_726_750 n h726 hN h0 h1 h2 h3 h4 h5

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 750 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4 h5

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4 a5
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1 a2 a3 a4 a5
  · exact h2 n (by omega) a0 a1 a2 a3 a4 a5

end OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
