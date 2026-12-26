import OMAReductions.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276825.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at k = 756 (cases in [607, 756]). -/

namespace OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_607 :
    ∃ x : ℕ, 0 < x ∧ x < 607 ∧ let q := 607 ^ 2 + 607 * x + x ^ 2; (607 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (607 - x) ∧ Nat.Prime q) :=
  ⟨44, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_608 :
    ∃ x : ℕ, 0 < x ∧ x < 608 ∧ let q := 608 ^ 2 + 608 * x + x ^ 2; (608 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (608 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_609 :
    ∃ x : ℕ, 0 < x ∧ x < 609 ∧ let q := 609 ^ 2 + 609 * x + x ^ 2; (609 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (609 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_610 :
    ∃ x : ℕ, 0 < x ∧ x < 610 ∧ let q := 610 ^ 2 + 610 * x + x ^ 2; (610 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (610 - x) ∧ Nat.Prime q) :=
  ⟨89, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_611 :
    ∃ x : ℕ, 0 < x ∧ x < 611 ∧ let q := 611 ^ 2 + 611 * x + x ^ 2; (611 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (611 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_612 :
    ∃ x : ℕ, 0 < x ∧ x < 612 ∧ let q := 612 ^ 2 + 612 * x + x ^ 2; (612 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (612 - x) ∧ Nat.Prime q) :=
  ⟨91, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_613 :
    ∃ x : ℕ, 0 < x ∧ x < 613 ∧ let q := 613 ^ 2 + 613 * x + x ^ 2; (613 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (613 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_614 :
    ∃ x : ℕ, 0 < x ∧ x < 614 ∧ let q := 614 ^ 2 + 614 * x + x ^ 2; (614 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (614 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_615 :
    ∃ x : ℕ, 0 < x ∧ x < 615 ∧ let q := 615 ^ 2 + 615 * x + x ^ 2; (615 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (615 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_616 :
    ∃ x : ℕ, 0 < x ∧ x < 616 ∧ let q := 616 ^ 2 + 616 * x + x ^ 2; (616 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (616 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_617 :
    ∃ x : ℕ, 0 < x ∧ x < 617 ∧ let q := 617 ^ 2 + 617 * x + x ^ 2; (617 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (617 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_618 :
    ∃ x : ℕ, 0 < x ∧ x < 618 ∧ let q := 618 ^ 2 + 618 * x + x ^ 2; (618 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (618 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_619 :
    ∃ x : ℕ, 0 < x ∧ x < 619 ∧ let q := 619 ^ 2 + 619 * x + x ^ 2; (619 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (619 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_620 :
    ∃ x : ℕ, 0 < x ∧ x < 620 ∧ let q := 620 ^ 2 + 620 * x + x ^ 2; (620 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (620 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_621 :
    ∃ x : ℕ, 0 < x ∧ x < 621 ∧ let q := 621 ^ 2 + 621 * x + x ^ 2; (621 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (621 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_622 :
    ∃ x : ℕ, 0 < x ∧ x < 622 ∧ let q := 622 ^ 2 + 622 * x + x ^ 2; (622 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (622 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_623 :
    ∃ x : ℕ, 0 < x ∧ x < 623 ∧ let q := 623 ^ 2 + 623 * x + x ^ 2; (623 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (623 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_624 :
    ∃ x : ℕ, 0 < x ∧ x < 624 ∧ let q := 624 ^ 2 + 624 * x + x ^ 2; (624 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (624 - x) ∧ Nat.Prime q) :=
  ⟨77, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_625 :
    ∃ x : ℕ, 0 < x ∧ x < 625 ∧ let q := 625 ^ 2 + 625 * x + x ^ 2; (625 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (625 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_626 :
    ∃ x : ℕ, 0 < x ∧ x < 626 ∧ let q := 626 ^ 2 + 626 * x + x ^ 2; (626 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (626 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_627 :
    ∃ x : ℕ, 0 < x ∧ x < 627 ∧ let q := 627 ^ 2 + 627 * x + x ^ 2; (627 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (627 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_628 :
    ∃ x : ℕ, 0 < x ∧ x < 628 ∧ let q := 628 ^ 2 + 628 * x + x ^ 2; (628 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (628 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_629 :
    ∃ x : ℕ, 0 < x ∧ x < 629 ∧ let q := 629 ^ 2 + 629 * x + x ^ 2; (629 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (629 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_630 :
    ∃ x : ℕ, 0 < x ∧ x < 630 ∧ let q := 630 ^ 2 + 630 * x + x ^ 2; (630 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (630 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_631 :
    ∃ x : ℕ, 0 < x ∧ x < 631 ∧ let q := 631 ^ 2 + 631 * x + x ^ 2; (631 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (631 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_632 :
    ∃ x : ℕ, 0 < x ∧ x < 632 ∧ let q := 632 ^ 2 + 632 * x + x ^ 2; (632 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (632 - x) ∧ Nat.Prime q) :=
  ⟨45, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_633 :
    ∃ x : ℕ, 0 < x ∧ x < 633 ∧ let q := 633 ^ 2 + 633 * x + x ^ 2; (633 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (633 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_634 :
    ∃ x : ℕ, 0 < x ∧ x < 634 ∧ let q := 634 ^ 2 + 634 * x + x ^ 2; (634 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (634 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_635 :
    ∃ x : ℕ, 0 < x ∧ x < 635 ∧ let q := 635 ^ 2 + 635 * x + x ^ 2; (635 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (635 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_636 :
    ∃ x : ℕ, 0 < x ∧ x < 636 ∧ let q := 636 ^ 2 + 636 * x + x ^ 2; (636 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (636 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_637 :
    ∃ x : ℕ, 0 < x ∧ x < 637 ∧ let q := 637 ^ 2 + 637 * x + x ^ 2; (637 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (637 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_638 :
    ∃ x : ℕ, 0 < x ∧ x < 638 ∧ let q := 638 ^ 2 + 638 * x + x ^ 2; (638 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (638 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_639 :
    ∃ x : ℕ, 0 < x ∧ x < 639 ∧ let q := 639 ^ 2 + 639 * x + x ^ 2; (639 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (639 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_640 :
    ∃ x : ℕ, 0 < x ∧ x < 640 ∧ let q := 640 ^ 2 + 640 * x + x ^ 2; (640 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (640 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_641 :
    ∃ x : ℕ, 0 < x ∧ x < 641 ∧ let q := 641 ^ 2 + 641 * x + x ^ 2; (641 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (641 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_642 :
    ∃ x : ℕ, 0 < x ∧ x < 642 ∧ let q := 642 ^ 2 + 642 * x + x ^ 2; (642 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (642 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_643 :
    ∃ x : ℕ, 0 < x ∧ x < 643 ∧ let q := 643 ^ 2 + 643 * x + x ^ 2; (643 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (643 - x) ∧ Nat.Prime q) :=
  ⟨30, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_644 :
    ∃ x : ℕ, 0 < x ∧ x < 644 ∧ let q := 644 ^ 2 + 644 * x + x ^ 2; (644 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (644 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_645 :
    ∃ x : ℕ, 0 < x ∧ x < 645 ∧ let q := 645 ^ 2 + 645 * x + x ^ 2; (645 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (645 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_646 :
    ∃ x : ℕ, 0 < x ∧ x < 646 ∧ let q := 646 ^ 2 + 646 * x + x ^ 2; (646 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (646 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_647 :
    ∃ x : ℕ, 0 < x ∧ x < 647 ∧ let q := 647 ^ 2 + 647 * x + x ^ 2; (647 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (647 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_648 :
    ∃ x : ℕ, 0 < x ∧ x < 648 ∧ let q := 648 ^ 2 + 648 * x + x ^ 2; (648 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (648 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_649 :
    ∃ x : ℕ, 0 < x ∧ x < 649 ∧ let q := 649 ^ 2 + 649 * x + x ^ 2; (649 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (649 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_650 :
    ∃ x : ℕ, 0 < x ∧ x < 650 ∧ let q := 650 ^ 2 + 650 * x + x ^ 2; (650 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (650 - x) ∧ Nat.Prime q) :=
  ⟨79, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_651 :
    ∃ x : ℕ, 0 < x ∧ x < 651 ∧ let q := 651 ^ 2 + 651 * x + x ^ 2; (651 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (651 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_652 :
    ∃ x : ℕ, 0 < x ∧ x < 652 ∧ let q := 652 ^ 2 + 652 * x + x ^ 2; (652 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (652 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_653 :
    ∃ x : ℕ, 0 < x ∧ x < 653 ∧ let q := 653 ^ 2 + 653 * x + x ^ 2; (653 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (653 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_654 :
    ∃ x : ℕ, 0 < x ∧ x < 654 ∧ let q := 654 ^ 2 + 654 * x + x ^ 2; (654 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (654 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_655 :
    ∃ x : ℕ, 0 < x ∧ x < 655 ∧ let q := 655 ^ 2 + 655 * x + x ^ 2; (655 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (655 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_656 :
    ∃ x : ℕ, 0 < x ∧ x < 656 ∧ let q := 656 ^ 2 + 656 * x + x ^ 2; (656 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (656 - x) ∧ Nat.Prime q) :=
  ⟨37, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_657 :
    ∃ x : ℕ, 0 < x ∧ x < 657 ∧ let q := 657 ^ 2 + 657 * x + x ^ 2; (657 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (657 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_658 :
    ∃ x : ℕ, 0 < x ∧ x < 658 ∧ let q := 658 ^ 2 + 658 * x + x ^ 2; (658 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (658 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_659 :
    ∃ x : ℕ, 0 < x ∧ x < 659 ∧ let q := 659 ^ 2 + 659 * x + x ^ 2; (659 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (659 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_660 :
    ∃ x : ℕ, 0 < x ∧ x < 660 ∧ let q := 660 ^ 2 + 660 * x + x ^ 2; (660 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (660 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_661 :
    ∃ x : ℕ, 0 < x ∧ x < 661 ∧ let q := 661 ^ 2 + 661 * x + x ^ 2; (661 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (661 - x) ∧ Nat.Prime q) :=
  ⟨30, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_662 :
    ∃ x : ℕ, 0 < x ∧ x < 662 ∧ let q := 662 ^ 2 + 662 * x + x ^ 2; (662 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (662 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_663 :
    ∃ x : ℕ, 0 < x ∧ x < 663 ∧ let q := 663 ^ 2 + 663 * x + x ^ 2; (663 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (663 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_664 :
    ∃ x : ℕ, 0 < x ∧ x < 664 ∧ let q := 664 ^ 2 + 664 * x + x ^ 2; (664 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (664 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_665 :
    ∃ x : ℕ, 0 < x ∧ x < 665 ∧ let q := 665 ^ 2 + 665 * x + x ^ 2; (665 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (665 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_666 :
    ∃ x : ℕ, 0 < x ∧ x < 666 ∧ let q := 666 ^ 2 + 666 * x + x ^ 2; (666 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (666 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_667 :
    ∃ x : ℕ, 0 < x ∧ x < 667 ∧ let q := 667 ^ 2 + 667 * x + x ^ 2; (667 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (667 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_668 :
    ∃ x : ℕ, 0 < x ∧ x < 668 ∧ let q := 668 ^ 2 + 668 * x + x ^ 2; (668 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (668 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_669 :
    ∃ x : ℕ, 0 < x ∧ x < 669 ∧ let q := 669 ^ 2 + 669 * x + x ^ 2; (669 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (669 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_670 :
    ∃ x : ℕ, 0 < x ∧ x < 670 ∧ let q := 670 ^ 2 + 670 * x + x ^ 2; (670 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (670 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_671 :
    ∃ x : ℕ, 0 < x ∧ x < 671 ∧ let q := 671 ^ 2 + 671 * x + x ^ 2; (671 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (671 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_672 :
    ∃ x : ℕ, 0 < x ∧ x < 672 ∧ let q := 672 ^ 2 + 672 * x + x ^ 2; (672 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (672 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_673 :
    ∃ x : ℕ, 0 < x ∧ x < 673 ∧ let q := 673 ^ 2 + 673 * x + x ^ 2; (673 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (673 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_674 :
    ∃ x : ℕ, 0 < x ∧ x < 674 ∧ let q := 674 ^ 2 + 674 * x + x ^ 2; (674 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (674 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_675 :
    ∃ x : ℕ, 0 < x ∧ x < 675 ∧ let q := 675 ^ 2 + 675 * x + x ^ 2; (675 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (675 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_676 :
    ∃ x : ℕ, 0 < x ∧ x < 676 ∧ let q := 676 ^ 2 + 676 * x + x ^ 2; (676 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (676 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_677 :
    ∃ x : ℕ, 0 < x ∧ x < 677 ∧ let q := 677 ^ 2 + 677 * x + x ^ 2; (677 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (677 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_678 :
    ∃ x : ℕ, 0 < x ∧ x < 678 ∧ let q := 678 ^ 2 + 678 * x + x ^ 2; (678 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (678 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_679 :
    ∃ x : ℕ, 0 < x ∧ x < 679 ∧ let q := 679 ^ 2 + 679 * x + x ^ 2; (679 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (679 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_680 :
    ∃ x : ℕ, 0 < x ∧ x < 680 ∧ let q := 680 ^ 2 + 680 * x + x ^ 2; (680 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (680 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_681 :
    ∃ x : ℕ, 0 < x ∧ x < 681 ∧ let q := 681 ^ 2 + 681 * x + x ^ 2; (681 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (681 - x) ∧ Nat.Prime q) :=
  ⟨38, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_682 :
    ∃ x : ℕ, 0 < x ∧ x < 682 ∧ let q := 682 ^ 2 + 682 * x + x ^ 2; (682 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (682 - x) ∧ Nat.Prime q) :=
  ⟨39, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_683 :
    ∃ x : ℕ, 0 < x ∧ x < 683 ∧ let q := 683 ^ 2 + 683 * x + x ^ 2; (683 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (683 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_684 :
    ∃ x : ℕ, 0 < x ∧ x < 684 ∧ let q := 684 ^ 2 + 684 * x + x ^ 2; (684 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (684 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_685 :
    ∃ x : ℕ, 0 < x ∧ x < 685 ∧ let q := 685 ^ 2 + 685 * x + x ^ 2; (685 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (685 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_686 :
    ∃ x : ℕ, 0 < x ∧ x < 686 ∧ let q := 686 ^ 2 + 686 * x + x ^ 2; (686 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (686 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_687 :
    ∃ x : ℕ, 0 < x ∧ x < 687 ∧ let q := 687 ^ 2 + 687 * x + x ^ 2; (687 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (687 - x) ∧ Nat.Prime q) :=
  ⟨70, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_688 :
    ∃ x : ℕ, 0 < x ∧ x < 688 ∧ let q := 688 ^ 2 + 688 * x + x ^ 2; (688 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (688 - x) ∧ Nat.Prime q) :=
  ⟨41, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_689 :
    ∃ x : ℕ, 0 < x ∧ x < 689 ∧ let q := 689 ^ 2 + 689 * x + x ^ 2; (689 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (689 - x) ∧ Nat.Prime q) :=
  ⟨30, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_690 :
    ∃ x : ℕ, 0 < x ∧ x < 690 ∧ let q := 690 ^ 2 + 690 * x + x ^ 2; (690 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (690 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_691 :
    ∃ x : ℕ, 0 < x ∧ x < 691 ∧ let q := 691 ^ 2 + 691 * x + x ^ 2; (691 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (691 - x) ∧ Nat.Prime q) :=
  ⟨50, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_692 :
    ∃ x : ℕ, 0 < x ∧ x < 692 ∧ let q := 692 ^ 2 + 692 * x + x ^ 2; (692 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (692 - x) ∧ Nat.Prime q) :=
  ⟨49, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_693 :
    ∃ x : ℕ, 0 < x ∧ x < 693 ∧ let q := 693 ^ 2 + 693 * x + x ^ 2; (693 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (693 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_694 :
    ∃ x : ℕ, 0 < x ∧ x < 694 ∧ let q := 694 ^ 2 + 694 * x + x ^ 2; (694 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (694 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_695 :
    ∃ x : ℕ, 0 < x ∧ x < 695 ∧ let q := 695 ^ 2 + 695 * x + x ^ 2; (695 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (695 - x) ∧ Nat.Prime q) :=
  ⟨48, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_696 :
    ∃ x : ℕ, 0 < x ∧ x < 696 ∧ let q := 696 ^ 2 + 696 * x + x ^ 2; (696 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (696 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_697 :
    ∃ x : ℕ, 0 < x ∧ x < 697 ∧ let q := 697 ^ 2 + 697 * x + x ^ 2; (697 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (697 - x) ∧ Nat.Prime q) :=
  ⟨38, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_698 :
    ∃ x : ℕ, 0 < x ∧ x < 698 ∧ let q := 698 ^ 2 + 698 * x + x ^ 2; (698 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (698 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_699 :
    ∃ x : ℕ, 0 < x ∧ x < 699 ∧ let q := 699 ^ 2 + 699 * x + x ^ 2; (699 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (699 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_700 :
    ∃ x : ℕ, 0 < x ∧ x < 700 ∧ let q := 700 ^ 2 + 700 * x + x ^ 2; (700 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (700 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_701 :
    ∃ x : ℕ, 0 < x ∧ x < 701 ∧ let q := 701 ^ 2 + 701 * x + x ^ 2; (701 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (701 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_702 :
    ∃ x : ℕ, 0 < x ∧ x < 702 ∧ let q := 702 ^ 2 + 702 * x + x ^ 2; (702 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (702 - x) ∧ Nat.Prime q) :=
  ⟨49, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_703 :
    ∃ x : ℕ, 0 < x ∧ x < 703 ∧ let q := 703 ^ 2 + 703 * x + x ^ 2; (703 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (703 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_704 :
    ∃ x : ℕ, 0 < x ∧ x < 704 ∧ let q := 704 ^ 2 + 704 * x + x ^ 2; (704 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (704 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_705 :
    ∃ x : ℕ, 0 < x ∧ x < 705 ∧ let q := 705 ^ 2 + 705 * x + x ^ 2; (705 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (705 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_706 :
    ∃ x : ℕ, 0 < x ∧ x < 706 ∧ let q := 706 ^ 2 + 706 * x + x ^ 2; (706 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (706 - x) ∧ Nat.Prime q) :=
  ⟨99, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_707 :
    ∃ x : ℕ, 0 < x ∧ x < 707 ∧ let q := 707 ^ 2 + 707 * x + x ^ 2; (707 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (707 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_708 :
    ∃ x : ℕ, 0 < x ∧ x < 708 ∧ let q := 708 ^ 2 + 708 * x + x ^ 2; (708 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (708 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_709 :
    ∃ x : ℕ, 0 < x ∧ x < 709 ∧ let q := 709 ^ 2 + 709 * x + x ^ 2; (709 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (709 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_710 :
    ∃ x : ℕ, 0 < x ∧ x < 710 ∧ let q := 710 ^ 2 + 710 * x + x ^ 2; (710 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (710 - x) ∧ Nat.Prime q) :=
  ⟨51, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_711 :
    ∃ x : ℕ, 0 < x ∧ x < 711 ∧ let q := 711 ^ 2 + 711 * x + x ^ 2; (711 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (711 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_712 :
    ∃ x : ℕ, 0 < x ∧ x < 712 ∧ let q := 712 ^ 2 + 712 * x + x ^ 2; (712 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (712 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_713 :
    ∃ x : ℕ, 0 < x ∧ x < 713 ∧ let q := 713 ^ 2 + 713 * x + x ^ 2; (713 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (713 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_714 :
    ∃ x : ℕ, 0 < x ∧ x < 714 ∧ let q := 714 ^ 2 + 714 * x + x ^ 2; (714 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (714 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_715 :
    ∃ x : ℕ, 0 < x ∧ x < 715 ∧ let q := 715 ^ 2 + 715 * x + x ^ 2; (715 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (715 - x) ∧ Nat.Prime q) :=
  ⟨38, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_716 :
    ∃ x : ℕ, 0 < x ∧ x < 716 ∧ let q := 716 ^ 2 + 716 * x + x ^ 2; (716 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (716 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_717 :
    ∃ x : ℕ, 0 < x ∧ x < 717 ∧ let q := 717 ^ 2 + 717 * x + x ^ 2; (717 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (717 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_718 :
    ∃ x : ℕ, 0 < x ∧ x < 718 ∧ let q := 718 ^ 2 + 718 * x + x ^ 2; (718 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (718 - x) ∧ Nat.Prime q) :=
  ⟨41, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_719 :
    ∃ x : ℕ, 0 < x ∧ x < 719 ∧ let q := 719 ^ 2 + 719 * x + x ^ 2; (719 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (719 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_720 :
    ∃ x : ℕ, 0 < x ∧ x < 720 ∧ let q := 720 ^ 2 + 720 * x + x ^ 2; (720 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (720 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_721 :
    ∃ x : ℕ, 0 < x ∧ x < 721 ∧ let q := 721 ^ 2 + 721 * x + x ^ 2; (721 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (721 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_722 :
    ∃ x : ℕ, 0 < x ∧ x < 722 ∧ let q := 722 ^ 2 + 722 * x + x ^ 2; (722 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (722 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_723 :
    ∃ x : ℕ, 0 < x ∧ x < 723 ∧ let q := 723 ^ 2 + 723 * x + x ^ 2; (723 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (723 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_724 :
    ∃ x : ℕ, 0 < x ∧ x < 724 ∧ let q := 724 ^ 2 + 724 * x + x ^ 2; (724 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (724 - x) ∧ Nat.Prime q) :=
  ⟨63, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_725 :
    ∃ x : ℕ, 0 < x ∧ x < 725 ∧ let q := 725 ^ 2 + 725 * x + x ^ 2; (725 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (725 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_726 :
    ∃ x : ℕ, 0 < x ∧ x < 726 ∧ let q := 726 ^ 2 + 726 * x + x ^ 2; (726 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (726 - x) ∧ Nat.Prime q) :=
  ⟨53, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_727 :
    ∃ x : ℕ, 0 < x ∧ x < 727 ∧ let q := 727 ^ 2 + 727 * x + x ^ 2; (727 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (727 - x) ∧ Nat.Prime q) :=
  ⟨84, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_728 :
    ∃ x : ℕ, 0 < x ∧ x < 728 ∧ let q := 728 ^ 2 + 728 * x + x ^ 2; (728 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (728 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_729 :
    ∃ x : ℕ, 0 < x ∧ x < 729 ∧ let q := 729 ^ 2 + 729 * x + x ^ 2; (729 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (729 - x) ∧ Nat.Prime q) :=
  ⟨52, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_730 :
    ∃ x : ℕ, 0 < x ∧ x < 730 ∧ let q := 730 ^ 2 + 730 * x + x ^ 2; (730 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (730 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_731 :
    ∃ x : ℕ, 0 < x ∧ x < 731 ∧ let q := 731 ^ 2 + 731 * x + x ^ 2; (731 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (731 - x) ∧ Nat.Prime q) :=
  ⟨70, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_732 :
    ∃ x : ℕ, 0 < x ∧ x < 732 ∧ let q := 732 ^ 2 + 732 * x + x ^ 2; (732 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (732 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_733 :
    ∃ x : ℕ, 0 < x ∧ x < 733 ∧ let q := 733 ^ 2 + 733 * x + x ^ 2; (733 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (733 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_734 :
    ∃ x : ℕ, 0 < x ∧ x < 734 ∧ let q := 734 ^ 2 + 734 * x + x ^ 2; (734 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (734 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_735 :
    ∃ x : ℕ, 0 < x ∧ x < 735 ∧ let q := 735 ^ 2 + 735 * x + x ^ 2; (735 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (735 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_736 :
    ∃ x : ℕ, 0 < x ∧ x < 736 ∧ let q := 736 ^ 2 + 736 * x + x ^ 2; (736 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (736 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_737 :
    ∃ x : ℕ, 0 < x ∧ x < 737 ∧ let q := 737 ^ 2 + 737 * x + x ^ 2; (737 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (737 - x) ∧ Nat.Prime q) :=
  ⟨54, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_738 :
    ∃ x : ℕ, 0 < x ∧ x < 738 ∧ let q := 738 ^ 2 + 738 * x + x ^ 2; (738 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (738 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_739 :
    ∃ x : ℕ, 0 < x ∧ x < 739 ∧ let q := 739 ^ 2 + 739 * x + x ^ 2; (739 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (739 - x) ∧ Nat.Prime q) :=
  ⟨38, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_740 :
    ∃ x : ℕ, 0 < x ∧ x < 740 ∧ let q := 740 ^ 2 + 740 * x + x ^ 2; (740 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (740 - x) ∧ Nat.Prime q) :=
  ⟨39, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_741 :
    ∃ x : ℕ, 0 < x ∧ x < 741 ∧ let q := 741 ^ 2 + 741 * x + x ^ 2; (741 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (741 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_742 :
    ∃ x : ℕ, 0 < x ∧ x < 742 ∧ let q := 742 ^ 2 + 742 * x + x ^ 2; (742 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (742 - x) ∧ Nat.Prime q) :=
  ⟨59, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_743 :
    ∃ x : ℕ, 0 < x ∧ x < 743 ∧ let q := 743 ^ 2 + 743 * x + x ^ 2; (743 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (743 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_744 :
    ∃ x : ℕ, 0 < x ∧ x < 744 ∧ let q := 744 ^ 2 + 744 * x + x ^ 2; (744 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (744 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_745 :
    ∃ x : ℕ, 0 < x ∧ x < 745 ∧ let q := 745 ^ 2 + 745 * x + x ^ 2; (745 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (745 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_746 :
    ∃ x : ℕ, 0 < x ∧ x < 746 ∧ let q := 746 ^ 2 + 746 * x + x ^ 2; (746 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (746 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_747 :
    ∃ x : ℕ, 0 < x ∧ x < 747 ∧ let q := 747 ^ 2 + 747 * x + x ^ 2; (747 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (747 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_748 :
    ∃ x : ℕ, 0 < x ∧ x < 748 ∧ let q := 748 ^ 2 + 748 * x + x ^ 2; (748 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (748 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_749 :
    ∃ x : ℕ, 0 < x ∧ x < 749 ∧ let q := 749 ^ 2 + 749 * x + x ^ 2; (749 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (749 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_750 :
    ∃ x : ℕ, 0 < x ∧ x < 750 ∧ let q := 750 ^ 2 + 750 * x + x ^ 2; (750 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (750 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_751 :
    ∃ x : ℕ, 0 < x ∧ x < 751 ∧ let q := 751 ^ 2 + 751 * x + x ^ 2; (751 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (751 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_752 :
    ∃ x : ℕ, 0 < x ∧ x < 752 ∧ let q := 752 ^ 2 + 752 * x + x ^ 2; (752 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (752 - x) ∧ Nat.Prime q) :=
  ⟨79, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_753 :
    ∃ x : ℕ, 0 < x ∧ x < 753 ∧ let q := 753 ^ 2 + 753 * x + x ^ 2; (753 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (753 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_754 :
    ∃ x : ℕ, 0 < x ∧ x < 754 ∧ let q := 754 ^ 2 + 754 * x + x ^ 2; (754 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (754 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_755 :
    ∃ x : ℕ, 0 < x ∧ x < 755 ∧ let q := 755 ^ 2 + 755 * x + x ^ 2; (755 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (755 - x) ∧ Nat.Prime q) :=
  ⟨36, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_756 :
    ∃ x : ℕ, 0 < x ∧ x < 756 ∧ let q := 756 ^ 2 + 756 * x + x ^ 2; (756 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (756 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩

private theorem block_607_631 (k : ℕ) (hlo : 607 ≤ k) (hhi : k ≤ 631) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
private theorem block_632_656 (k : ℕ) (hlo : 632 ≤ k) (hhi : k ≤ 656) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
private theorem block_657_681 (k : ℕ) (hlo : 657 ≤ k) (hhi : k ≤ 681) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
private theorem block_682_706 (k : ℕ) (hlo : 682 ≤ k) (hhi : k ≤ 706) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
private theorem block_707_731 (k : ℕ) (hlo : 707 ≤ k) (hhi : k ≤ 731) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
private theorem block_732_756 (k : ℕ) (hlo : 732 ≤ k) (hhi : k ≤ 756) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756

private theorem of_range (k : ℕ) (hlo : 607 ≤ k) (hN : k ≤ 756) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  rcases Nat.lt_or_ge k 632 with h632 | h632
  · exact block_607_631 k hlo (Nat.lt_succ_iff.mp h632)
  rcases Nat.lt_or_ge k 657 with h657 | h657
  · exact block_632_656 k h632 (Nat.lt_succ_iff.mp h657)
  rcases Nat.lt_or_ge k 682 with h682 | h682
  · exact block_657_681 k h657 (Nat.lt_succ_iff.mp h682)
  rcases Nat.lt_or_ge k 707 with h707 | h707
  · exact block_682_706 k h682 (Nat.lt_succ_iff.mp h707)
  rcases Nat.lt_or_ge k 732 with h732 | h732
  · exact block_707_731 k h707 (Nat.lt_succ_iff.mp h732)
  exact block_732_756 k h732 hN

def H1 : Prop := ∀ k : ℕ, 606 < k → k ≤ 756 → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

def H2 : Prop := ∀ k : ℕ, 756 < k → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 607 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 756
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
