import OMAReductions.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230121.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 760 (cases in [611, 760]). -/

namespace OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_611 (hm : 611 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 611)) (h9 : 611 % 11 ≠ 9) (h10 : 611 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 611 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_612 (hm : 612 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 612)) (h9 : 612 % 11 ≠ 9) (h10 : 612 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 612 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_613 (hm : 613 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 613)) (h9 : 613 % 11 ≠ 9) (h10 : 613 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 613 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_614 (hm : 614 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 614)) (h9 : 614 % 11 ≠ 9) (h10 : 614 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 614 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_615 (hm : 615 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 615)) (h9 : 615 % 11 ≠ 9) (h10 : 615 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 615 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_616 (hm : 616 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 616)) (h9 : 616 % 11 ≠ 9) (h10 : 616 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 616 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_617 (hm : 617 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 617)) (h9 : 617 % 11 ≠ 9) (h10 : 617 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 617 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_618 (hm : 618 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 618)) (h9 : 618 % 11 ≠ 9) (h10 : 618 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 618 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_619 (hm : 619 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 619)) (h9 : 619 % 11 ≠ 9) (h10 : 619 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 619 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_620 (hm : 620 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 620)) (h9 : 620 % 11 ≠ 9) (h10 : 620 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 620 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_621 (hm : 621 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 621)) (h9 : 621 % 11 ≠ 9) (h10 : 621 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 621 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_622 (hm : 622 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 622)) (h9 : 622 % 11 ≠ 9) (h10 : 622 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 622 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_623 (hm : 623 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 623)) (h9 : 623 % 11 ≠ 9) (h10 : 623 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 623 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_624 (hm : 624 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 624)) (h9 : 624 % 11 ≠ 9) (h10 : 624 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 624 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_625 (hm : 625 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 625)) (h9 : 625 % 11 ≠ 9) (h10 : 625 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 625 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_626 (hm : 626 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 626)) (h9 : 626 % 11 ≠ 9) (h10 : 626 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 626 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_627 (hm : 627 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 627)) (h9 : 627 % 11 ≠ 9) (h10 : 627 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 627 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_628 (hm : 628 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 628)) (h9 : 628 % 11 ≠ 9) (h10 : 628 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 628 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_629 (hm : 629 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 629)) (h9 : 629 % 11 ≠ 9) (h10 : 629 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 629 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_630 (hm : 630 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 630)) (h9 : 630 % 11 ≠ 9) (h10 : 630 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 630 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_631 (hm : 631 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 631)) (h9 : 631 % 11 ≠ 9) (h10 : 631 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 631 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_632 (hm : 632 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 632)) (h9 : 632 % 11 ≠ 9) (h10 : 632 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 632 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_633 (hm : 633 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 633)) (h9 : 633 % 11 ≠ 9) (h10 : 633 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 633 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_634 (hm : 634 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 634)) (h9 : 634 % 11 ≠ 9) (h10 : 634 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 634 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_635 (hm : 635 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 635)) (h9 : 635 % 11 ≠ 9) (h10 : 635 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 635 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 81, 551, 557, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_636 (hm : 636 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 636)) (h9 : 636 % 11 ≠ 9) (h10 : 636 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 636 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_637 (hm : 637 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 637)) (h9 : 637 % 11 ≠ 9) (h10 : 637 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 637 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_638 (hm : 638 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 638)) (h9 : 638 % 11 ≠ 9) (h10 : 638 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 638 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_639 (hm : 639 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 639)) (h9 : 639 % 11 ≠ 9) (h10 : 639 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 639 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_640 (hm : 640 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 640)) (h9 : 640 % 11 ≠ 9) (h10 : 640 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 640 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_641 (hm : 641 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 641)) (h9 : 641 % 11 ≠ 9) (h10 : 641 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 641 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_642 (hm : 642 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 642)) (h9 : 642 % 11 ≠ 9) (h10 : 642 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 642 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_643 (hm : 643 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 643)) (h9 : 643 % 11 ≠ 9) (h10 : 643 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 643 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_644 (hm : 644 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 644)) (h9 : 644 % 11 ≠ 9) (h10 : 644 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 644 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_645 (hm : 645 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 645)) (h9 : 645 % 11 ≠ 9) (h10 : 645 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 645 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show 4 ^ 2 + 5 * 4 + 7 ∣ 645 from ⟨15, by norm_num⟩) (hd 4 (by norm_num))
private theorem exists_646 (hm : 646 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 646)) (h9 : 646 % 11 ≠ 9) (h10 : 646 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 646 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_647 (hm : 647 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 647)) (h9 : 647 % 11 ≠ 9) (h10 : 647 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 647 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_648 (hm : 648 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 648)) (h9 : 648 % 11 ≠ 9) (h10 : 648 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 648 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_649 (hm : 649 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 649)) (h9 : 649 % 11 ≠ 9) (h10 : 649 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 649 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_650 (hm : 650 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 650)) (h9 : 650 % 11 ≠ 9) (h10 : 650 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 650 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_651 (hm : 651 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 651)) (h9 : 651 % 11 ≠ 9) (h10 : 651 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 651 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_652 (hm : 652 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 652)) (h9 : 652 % 11 ≠ 9) (h10 : 652 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 652 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_653 (hm : 653 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 653)) (h9 : 653 % 11 ≠ 9) (h10 : 653 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 653 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_654 (hm : 654 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 654)) (h9 : 654 % 11 ≠ 9) (h10 : 654 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 654 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_655 (hm : 655 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 655)) (h9 : 655 % 11 ≠ 9) (h10 : 655 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 655 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨6, 34, 615, 616, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_656 (hm : 656 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 656)) (h9 : 656 % 11 ≠ 9) (h10 : 656 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 656 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_657 (hm : 657 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 657)) (h9 : 657 % 11 ≠ 9) (h10 : 657 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 657 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_658 (hm : 658 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 658)) (h9 : 658 % 11 ≠ 9) (h10 : 658 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 658 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_659 (hm : 659 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 659)) (h9 : 659 % 11 ≠ 9) (h10 : 659 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 659 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_660 (hm : 660 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 660)) (h9 : 660 % 11 ≠ 9) (h10 : 660 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 660 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_661 (hm : 661 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 661)) (h9 : 661 % 11 ≠ 9) (h10 : 661 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 661 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_662 (hm : 662 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 662)) (h9 : 662 % 11 ≠ 9) (h10 : 662 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 662 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_663 (hm : 663 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 663)) (h9 : 663 % 11 ≠ 9) (h10 : 663 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 663 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_664 (hm : 664 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 664)) (h9 : 664 % 11 ≠ 9) (h10 : 664 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 664 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_665 (hm : 665 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 665)) (h9 : 665 % 11 ≠ 9) (h10 : 665 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 665 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show 9 ^ 2 + 5 * 9 + 7 ∣ 665 from ⟨5, by norm_num⟩) (hd 9 (by norm_num))
private theorem exists_666 (hm : 666 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 666)) (h9 : 666 % 11 ≠ 9) (h10 : 666 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 666 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_667 (hm : 667 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 667)) (h9 : 667 % 11 ≠ 9) (h10 : 667 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 667 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_668 (hm : 668 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 668)) (h9 : 668 % 11 ≠ 9) (h10 : 668 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 668 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_669 (hm : 669 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 669)) (h9 : 669 % 11 ≠ 9) (h10 : 669 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 669 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_670 (hm : 670 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 670)) (h9 : 670 % 11 ≠ 9) (h10 : 670 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 670 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_671 (hm : 671 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 671)) (h9 : 671 % 11 ≠ 9) (h10 : 671 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 671 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_672 (hm : 672 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 672)) (h9 : 672 % 11 ≠ 9) (h10 : 672 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 672 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_673 (hm : 673 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 673)) (h9 : 673 % 11 ≠ 9) (h10 : 673 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 673 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_674 (hm : 674 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 674)) (h9 : 674 % 11 ≠ 9) (h10 : 674 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 674 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_675 (hm : 675 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 675)) (h9 : 675 % 11 ≠ 9) (h10 : 675 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 675 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨2, 264, 409, 487, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_676 (hm : 676 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 676)) (h9 : 676 % 11 ≠ 9) (h10 : 676 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 676 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_677 (hm : 677 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 677)) (h9 : 677 % 11 ≠ 9) (h10 : 677 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 677 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_678 (hm : 678 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 678)) (h9 : 678 % 11 ≠ 9) (h10 : 678 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 678 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_679 (hm : 679 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 679)) (h9 : 679 % 11 ≠ 9) (h10 : 679 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 679 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_680 (hm : 680 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 680)) (h9 : 680 % 11 ≠ 9) (h10 : 680 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 680 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_681 (hm : 681 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 681)) (h9 : 681 % 11 ≠ 9) (h10 : 681 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 681 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_682 (hm : 682 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 682)) (h9 : 682 % 11 ≠ 9) (h10 : 682 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 682 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_683 (hm : 683 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 683)) (h9 : 683 % 11 ≠ 9) (h10 : 683 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 683 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_684 (hm : 684 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 684)) (h9 : 684 % 11 ≠ 9) (h10 : 684 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 684 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_685 (hm : 685 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 685)) (h9 : 685 % 11 ≠ 9) (h10 : 685 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 685 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 303, 381, 487, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_686 (hm : 686 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 686)) (h9 : 686 % 11 ≠ 9) (h10 : 686 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 686 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_687 (hm : 687 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 687)) (h9 : 687 % 11 ≠ 9) (h10 : 687 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 687 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_688 (hm : 688 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 688)) (h9 : 688 % 11 ≠ 9) (h10 : 688 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 688 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_689 (hm : 689 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 689)) (h9 : 689 % 11 ≠ 9) (h10 : 689 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 689 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_690 (hm : 690 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 690)) (h9 : 690 % 11 ≠ 9) (h10 : 690 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 690 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_691 (hm : 691 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 691)) (h9 : 691 % 11 ≠ 9) (h10 : 691 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 691 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_692 (hm : 692 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 692)) (h9 : 692 % 11 ≠ 9) (h10 : 692 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 692 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_693 (hm : 693 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 693)) (h9 : 693 % 11 ≠ 9) (h10 : 693 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 693 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_694 (hm : 694 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 694)) (h9 : 694 % 11 ≠ 9) (h10 : 694 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 694 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_695 (hm : 695 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 695)) (h9 : 695 % 11 ≠ 9) (h10 : 695 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 695 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 50, 641, 643, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_696 (hm : 696 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 696)) (h9 : 696 % 11 ≠ 9) (h10 : 696 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 696 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_697 (hm : 697 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 697)) (h9 : 697 % 11 ≠ 9) (h10 : 697 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 697 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_698 (hm : 698 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 698)) (h9 : 698 % 11 ≠ 9) (h10 : 698 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 698 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_699 (hm : 699 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 699)) (h9 : 699 % 11 ≠ 9) (h10 : 699 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 699 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_700 (hm : 700 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 700)) (h9 : 700 % 11 ≠ 9) (h10 : 700 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 700 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_701 (hm : 701 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 701)) (h9 : 701 % 11 ≠ 9) (h10 : 701 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 701 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_702 (hm : 702 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 702)) (h9 : 702 % 11 ≠ 9) (h10 : 702 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 702 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_703 (hm : 703 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 703)) (h9 : 703 % 11 ≠ 9) (h10 : 703 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 703 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_704 (hm : 704 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 704)) (h9 : 704 % 11 ≠ 9) (h10 : 704 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 704 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_705 (hm : 705 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 705)) (h9 : 705 % 11 ≠ 9) (h10 : 705 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 705 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 114, 590, 601, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_706 (hm : 706 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 706)) (h9 : 706 % 11 ≠ 9) (h10 : 706 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 706 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_707 (hm : 707 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 707)) (h9 : 707 % 11 ≠ 9) (h10 : 707 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 707 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_708 (hm : 708 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 708)) (h9 : 708 % 11 ≠ 9) (h10 : 708 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 708 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_709 (hm : 709 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 709)) (h9 : 709 % 11 ≠ 9) (h10 : 709 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 709 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_710 (hm : 710 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 710)) (h9 : 710 % 11 ≠ 9) (h10 : 710 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 710 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_711 (hm : 711 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 711)) (h9 : 711 % 11 ≠ 9) (h10 : 711 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 711 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_712 (hm : 712 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 712)) (h9 : 712 % 11 ≠ 9) (h10 : 712 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 712 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_713 (hm : 713 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 713)) (h9 : 713 % 11 ≠ 9) (h10 : 713 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 713 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_714 (hm : 714 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 714)) (h9 : 714 % 11 ≠ 9) (h10 : 714 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 714 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_715 (hm : 715 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 715)) (h9 : 715 % 11 ≠ 9) (h10 : 715 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 715 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show 1 ^ 2 + 5 * 1 + 7 ∣ 715 from ⟨55, by norm_num⟩) (hd 1 (by norm_num))
private theorem exists_716 (hm : 716 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 716)) (h9 : 716 % 11 ≠ 9) (h10 : 716 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 716 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_717 (hm : 717 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 717)) (h9 : 717 % 11 ≠ 9) (h10 : 717 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 717 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_718 (hm : 718 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 718)) (h9 : 718 % 11 ≠ 9) (h10 : 718 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 718 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_719 (hm : 719 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 719)) (h9 : 719 % 11 ≠ 9) (h10 : 719 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 719 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_720 (hm : 720 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 720)) (h9 : 720 % 11 ≠ 9) (h10 : 720 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 720 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_721 (hm : 721 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 721)) (h9 : 721 % 11 ≠ 9) (h10 : 721 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 721 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_722 (hm : 722 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 722)) (h9 : 722 % 11 ≠ 9) (h10 : 722 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 722 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_723 (hm : 723 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 723)) (h9 : 723 % 11 ≠ 9) (h10 : 723 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 723 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_724 (hm : 724 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 724)) (h9 : 724 % 11 ≠ 9) (h10 : 724 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 724 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_725 (hm : 725 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 725)) (h9 : 725 % 11 ≠ 9) (h10 : 725 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 725 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_726 (hm : 726 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 726)) (h9 : 726 % 11 ≠ 9) (h10 : 726 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 726 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_727 (hm : 727 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 727)) (h9 : 727 % 11 ≠ 9) (h10 : 727 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 727 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_728 (hm : 728 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 728)) (h9 : 728 % 11 ≠ 9) (h10 : 728 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 728 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_729 (hm : 729 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 729)) (h9 : 729 % 11 ≠ 9) (h10 : 729 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 729 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_730 (hm : 730 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 730)) (h9 : 730 % 11 ≠ 9) (h10 : 730 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 730 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_731 (hm : 731 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 731)) (h9 : 731 % 11 ≠ 9) (h10 : 731 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 731 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_732 (hm : 732 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 732)) (h9 : 732 % 11 ≠ 9) (h10 : 732 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 732 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_733 (hm : 733 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 733)) (h9 : 733 % 11 ≠ 9) (h10 : 733 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 733 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_734 (hm : 734 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 734)) (h9 : 734 % 11 ≠ 9) (h10 : 734 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 734 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_735 (hm : 735 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 735)) (h9 : 735 % 11 ≠ 9) (h10 : 735 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 735 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_736 (hm : 736 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 736)) (h9 : 736 % 11 ≠ 9) (h10 : 736 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 736 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_737 (hm : 737 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 737)) (h9 : 737 % 11 ≠ 9) (h10 : 737 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 737 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_738 (hm : 738 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 738)) (h9 : 738 % 11 ≠ 9) (h10 : 738 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 738 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_739 (hm : 739 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 739)) (h9 : 739 % 11 ≠ 9) (h10 : 739 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 739 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_740 (hm : 740 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 740)) (h9 : 740 % 11 ≠ 9) (h10 : 740 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 740 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_741 (hm : 741 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 741)) (h9 : 741 % 11 ≠ 9) (h10 : 741 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 741 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_742 (hm : 742 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 742)) (h9 : 742 % 11 ≠ 9) (h10 : 742 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 742 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_743 (hm : 743 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 743)) (h9 : 743 % 11 ≠ 9) (h10 : 743 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 743 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_744 (hm : 744 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 744)) (h9 : 744 % 11 ≠ 9) (h10 : 744 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 744 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_745 (hm : 745 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 745)) (h9 : 745 % 11 ≠ 9) (h10 : 745 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 745 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 135, 605, 620, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_746 (hm : 746 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 746)) (h9 : 746 % 11 ≠ 9) (h10 : 746 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 746 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_747 (hm : 747 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 747)) (h9 : 747 % 11 ≠ 9) (h10 : 747 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 747 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_748 (hm : 748 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 748)) (h9 : 748 % 11 ≠ 9) (h10 : 748 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 748 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_749 (hm : 749 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 749)) (h9 : 749 % 11 ≠ 9) (h10 : 749 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 749 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_750 (hm : 750 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 750)) (h9 : 750 % 11 ≠ 9) (h10 : 750 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 750 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_751 (hm : 751 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 751)) (h9 : 751 % 11 ≠ 9) (h10 : 751 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 751 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_752 (hm : 752 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 752)) (h9 : 752 % 11 ≠ 9) (h10 : 752 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 752 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_753 (hm : 753 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 753)) (h9 : 753 % 11 ≠ 9) (h10 : 753 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 753 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_754 (hm : 754 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 754)) (h9 : 754 % 11 ≠ 9) (h10 : 754 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 754 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_755 (hm : 755 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 755)) (h9 : 755 % 11 ≠ 9) (h10 : 755 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 755 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 144, 606, 623, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_756 (hm : 756 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 756)) (h9 : 756 % 11 ≠ 9) (h10 : 756 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 756 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_757 (hm : 757 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 757)) (h9 : 757 % 11 ≠ 9) (h10 : 757 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 757 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_758 (hm : 758 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 758)) (h9 : 758 % 11 ≠ 9) (h10 : 758 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 758 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_759 (hm : 759 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 759)) (h9 : 759 % 11 ≠ 9) (h10 : 759 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 759 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_760 (hm : 760 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 760)) (h9 : 760 % 11 ≠ 9) (h10 : 760 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 760 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)

private theorem block_611_635 (n : ℕ) (hlo : 611 ≤ n) (hhi : n ≤ 635) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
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
private theorem block_636_660 (n : ℕ) (hlo : 636 ≤ n) (hhi : n ≤ 660) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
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
private theorem block_661_685 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 685) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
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
private theorem block_686_710 (n : ℕ) (hlo : 686 ≤ n) (hhi : n ≤ 710) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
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
  · exact exists_701 h0 h1 h2 h3
  · exact exists_702 h0 h1 h2 h3
  · exact exists_703 h0 h1 h2 h3
  · exact exists_704 h0 h1 h2 h3
  · exact exists_705 h0 h1 h2 h3
  · exact exists_706 h0 h1 h2 h3
  · exact exists_707 h0 h1 h2 h3
  · exact exists_708 h0 h1 h2 h3
  · exact exists_709 h0 h1 h2 h3
  · exact exists_710 h0 h1 h2 h3
private theorem block_711_735 (n : ℕ) (hlo : 711 ≤ n) (hhi : n ≤ 735) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_711 h0 h1 h2 h3
  · exact exists_712 h0 h1 h2 h3
  · exact exists_713 h0 h1 h2 h3
  · exact exists_714 h0 h1 h2 h3
  · exact exists_715 h0 h1 h2 h3
  · exact exists_716 h0 h1 h2 h3
  · exact exists_717 h0 h1 h2 h3
  · exact exists_718 h0 h1 h2 h3
  · exact exists_719 h0 h1 h2 h3
  · exact exists_720 h0 h1 h2 h3
  · exact exists_721 h0 h1 h2 h3
  · exact exists_722 h0 h1 h2 h3
  · exact exists_723 h0 h1 h2 h3
  · exact exists_724 h0 h1 h2 h3
  · exact exists_725 h0 h1 h2 h3
  · exact exists_726 h0 h1 h2 h3
  · exact exists_727 h0 h1 h2 h3
  · exact exists_728 h0 h1 h2 h3
  · exact exists_729 h0 h1 h2 h3
  · exact exists_730 h0 h1 h2 h3
  · exact exists_731 h0 h1 h2 h3
  · exact exists_732 h0 h1 h2 h3
  · exact exists_733 h0 h1 h2 h3
  · exact exists_734 h0 h1 h2 h3
  · exact exists_735 h0 h1 h2 h3
private theorem block_736_760 (n : ℕ) (hlo : 736 ≤ n) (hhi : n ≤ 760) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_736 h0 h1 h2 h3
  · exact exists_737 h0 h1 h2 h3
  · exact exists_738 h0 h1 h2 h3
  · exact exists_739 h0 h1 h2 h3
  · exact exists_740 h0 h1 h2 h3
  · exact exists_741 h0 h1 h2 h3
  · exact exists_742 h0 h1 h2 h3
  · exact exists_743 h0 h1 h2 h3
  · exact exists_744 h0 h1 h2 h3
  · exact exists_745 h0 h1 h2 h3
  · exact exists_746 h0 h1 h2 h3
  · exact exists_747 h0 h1 h2 h3
  · exact exists_748 h0 h1 h2 h3
  · exact exists_749 h0 h1 h2 h3
  · exact exists_750 h0 h1 h2 h3
  · exact exists_751 h0 h1 h2 h3
  · exact exists_752 h0 h1 h2 h3
  · exact exists_753 h0 h1 h2 h3
  · exact exists_754 h0 h1 h2 h3
  · exact exists_755 h0 h1 h2 h3
  · exact exists_756 h0 h1 h2 h3
  · exact exists_757 h0 h1 h2 h3
  · exact exists_758 h0 h1 h2 h3
  · exact exists_759 h0 h1 h2 h3
  · exact exists_760 h0 h1 h2 h3

private theorem of_range (n : ℕ) (hlo : 611 ≤ n) (hN : n ≤ 760) (h0 : n % 10 = 5) (h1 : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.lt_or_ge n 636 with h636 | h636
  · exact block_611_635 n hlo (Nat.lt_succ_iff.mp h636) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact block_636_660 n h636 (Nat.lt_succ_iff.mp h661) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 686 with h686 | h686
  · exact block_661_685 n h661 (Nat.lt_succ_iff.mp h686) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 711 with h711 | h711
  · exact block_686_710 n h686 (Nat.lt_succ_iff.mp h711) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 736 with h736 | h736
  · exact block_711_735 n h711 (Nat.lt_succ_iff.mp h736) h0 h1 h2 h3
  exact block_736_760 n h736 hN h0 h1 h2 h3

def H1 : Prop := ∀ n : ℕ, 610 < n → n ≤ 760 → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 760 < n → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3
  have hl : 611 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3
  by_cases hle : n ≤ 760
  · exact h1 n hlo hle a0 a1 a2 a3
  · exact h2 n (by omega) a0 a1 a2 a3

end OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
