import OMAReductions.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 (hpos : 0 < 751) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 751)) (h69984 : 751 % 69984 ≠ 0) (h8 : 751 % 8 ≠ 0) (h26 : 751 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(751:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨185, 17, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hpos : 0 < 752) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 752)) (h69984 : 752 % 69984 ≠ 0) (h8 : 752 % 8 ≠ 0) (h26 : 752 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(752:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_753 (hpos : 0 < 753) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 753)) (h69984 : 753 % 69984 ≠ 0) (h8 : 753 % 8 ≠ 0) (h26 : 753 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(753:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hpos : 0 < 754) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 754)) (h69984 : 754 % 69984 ≠ 0) (h8 : 754 % 8 ≠ 0) (h26 : 754 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(754:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨734, 81, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (hpos : 0 < 755) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 755)) (h69984 : 755 % 69984 ≠ 0) (h8 : 755 % 8 ≠ 0) (h26 : 755 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(755:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hpos : 0 < 756) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 756)) (h69984 : 756 % 69984 ≠ 0) (h8 : 756 % 8 ≠ 0) (h26 : 756 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(756:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (hpos : 0 < 757) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 757)) (h69984 : 757 % 69984 ≠ 0) (h8 : 757 % 8 ≠ 0) (h26 : 757 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(757:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨67, 11, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hpos : 0 < 758) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 758)) (h69984 : 758 % 69984 ≠ 0) (h8 : 758 % 8 ≠ 0) (h26 : 758 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(758:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨128, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (hpos : 0 < 759) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 759)) (h69984 : 759 % 69984 ≠ 0) (h8 : 759 % 8 ≠ 0) (h26 : 759 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(759:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hpos : 0 < 760) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 760)) (h69984 : 760 % 69984 ≠ 0) (h8 : 760 % 8 ≠ 0) (h26 : 760 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(760:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_761 (hpos : 0 < 761) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 761)) (h69984 : 761 % 69984 ≠ 0) (h8 : 761 % 8 ≠ 0) (h26 : 761 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(761:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hpos : 0 < 762) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 762)) (h69984 : 762 % 69984 ≠ 0) (h8 : 762 % 8 ≠ 0) (h26 : 762 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(762:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (hpos : 0 < 763) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 763)) (h69984 : 763 % 69984 ≠ 0) (h8 : 763 % 8 ≠ 0) (h26 : 763 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(763:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hpos : 0 < 764) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 764)) (h69984 : 764 % 69984 ≠ 0) (h8 : 764 % 8 ≠ 0) (h26 : 764 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(764:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨150, 10, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (hpos : 0 < 765) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 765)) (h69984 : 765 % 69984 ≠ 0) (h8 : 765 % 8 ≠ 0) (h26 : 765 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(765:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨143, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hpos : 0 < 766) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 766)) (h69984 : 766 % 69984 ≠ 0) (h8 : 766 % 8 ≠ 0) (h26 : 766 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(766:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨166, 29, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (hpos : 0 < 767) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 767)) (h69984 : 767 % 69984 ≠ 0) (h8 : 767 % 8 ≠ 0) (h26 : 767 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(767:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hpos : 0 < 768) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 768)) (h69984 : 768 % 69984 ≠ 0) (h8 : 768 % 8 ≠ 0) (h26 : 768 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(768:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_769 (hpos : 0 < 769) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 769)) (h69984 : 769 % 69984 ≠ 0) (h8 : 769 % 8 ≠ 0) (h26 : 769 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(769:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hpos : 0 < 770) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 770)) (h69984 : 770 % 69984 ≠ 0) (h8 : 770 % 8 ≠ 0) (h26 : 770 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(770:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (hpos : 0 < 771) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 771)) (h69984 : 771 % 69984 ≠ 0) (h8 : 771 % 8 ≠ 0) (h26 : 771 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(771:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (hpos : 0 < 772) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 772)) (h69984 : 772 % 69984 ≠ 0) (h8 : 772 % 8 ≠ 0) (h26 : 772 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(772:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨194, 32, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (hpos : 0 < 773) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 773)) (h69984 : 773 % 69984 ≠ 0) (h8 : 773 % 8 ≠ 0) (h26 : 773 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(773:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨212, 35, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hpos : 0 < 774) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 774)) (h69984 : 774 % 69984 ≠ 0) (h8 : 774 % 8 ≠ 0) (h26 : 774 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(774:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (hpos : 0 < 775) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 775)) (h69984 : 775 % 69984 ≠ 0) (h8 : 775 % 8 ≠ 0) (h26 : 775 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(775:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_776 (hpos : 0 < 776) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 776)) (h69984 : 776 % 69984 ≠ 0) (h8 : 776 % 8 ≠ 0) (h26 : 776 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(776:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_777 (hpos : 0 < 777) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 777)) (h69984 : 777 % 69984 ≠ 0) (h8 : 777 % 8 ≠ 0) (h26 : 777 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(777:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hpos : 0 < 778) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 778)) (h69984 : 778 % 69984 ≠ 0) (h8 : 778 % 8 ≠ 0) (h26 : 778 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(778:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨60, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hpos : 0 < 779) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 779)) (h69984 : 779 % 69984 ≠ 0) (h8 : 779 % 8 ≠ 0) (h26 : 779 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(779:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hpos : 0 < 780) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 780)) (h69984 : 780 % 69984 ≠ 0) (h8 : 780 % 8 ≠ 0) (h26 : 780 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(780:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨198, 2, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (hpos : 0 < 781) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 781)) (h69984 : 781 % 69984 ≠ 0) (h8 : 781 % 8 ≠ 0) (h26 : 781 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(781:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨626, 39, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (hpos : 0 < 782) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 782)) (h69984 : 782 % 69984 ≠ 0) (h8 : 782 % 8 ≠ 0) (h26 : 782 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(782:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (hpos : 0 < 783) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 783)) (h69984 : 783 % 69984 ≠ 0) (h8 : 783 % 8 ≠ 0) (h26 : 783 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(783:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (hpos : 0 < 784) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 784)) (h69984 : 784 % 69984 ≠ 0) (h8 : 784 % 8 ≠ 0) (h26 : 784 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(784:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_785 (hpos : 0 < 785) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 785)) (h69984 : 785 % 69984 ≠ 0) (h8 : 785 % 8 ≠ 0) (h26 : 785 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(785:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨81, 15, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hpos : 0 < 786) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 786)) (h69984 : 786 % 69984 ≠ 0) (h8 : 786 % 8 ≠ 0) (h26 : 786 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(786:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨90, 17, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (hpos : 0 < 787) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 787)) (h69984 : 787 % 69984 ≠ 0) (h8 : 787 % 8 ≠ 0) (h26 : 787 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(787:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨198, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hpos : 0 < 788) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 788)) (h69984 : 788 % 69984 ≠ 0) (h8 : 788 % 8 ≠ 0) (h26 : 788 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(788:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hpos : 0 < 789) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 789)) (h69984 : 789 % 69984 ≠ 0) (h8 : 789 % 8 ≠ 0) (h26 : 789 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(789:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨104, 3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (hpos : 0 < 790) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 790)) (h69984 : 790 % 69984 ≠ 0) (h8 : 790 % 8 ≠ 0) (h26 : 790 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(790:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (hpos : 0 < 791) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 791)) (h69984 : 791 % 69984 ≠ 0) (h8 : 791 % 8 ≠ 0) (h26 : 791 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(791:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hpos : 0 < 792) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 792)) (h69984 : 792 % 69984 ≠ 0) (h8 : 792 % 8 ≠ 0) (h26 : 792 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(792:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_793 (hpos : 0 < 793) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 793)) (h69984 : 793 % 69984 ≠ 0) (h8 : 793 % 8 ≠ 0) (h26 : 793 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(793:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (hpos : 0 < 794) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 794)) (h69984 : 794 % 69984 ≠ 0) (h8 : 794 % 8 ≠ 0) (h26 : 794 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(794:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨514, 41, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (hpos : 0 < 795) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 795)) (h69984 : 795 % 69984 ≠ 0) (h8 : 795 % 8 ≠ 0) (h26 : 795 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(795:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨206, 30, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hpos : 0 < 796) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 796)) (h69984 : 796 % 69984 ≠ 0) (h8 : 796 % 8 ≠ 0) (h26 : 796 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(796:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (hpos : 0 < 797) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 797)) (h69984 : 797 % 69984 ≠ 0) (h8 : 797 % 8 ≠ 0) (h26 : 797 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(797:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hpos : 0 < 798) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 798)) (h69984 : 798 % 69984 ≠ 0) (h8 : 798 % 8 ≠ 0) (h26 : 798 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(798:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (hpos : 0 < 799) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 799)) (h69984 : 799 % 69984 ≠ 0) (h8 : 799 % 8 ≠ 0) (h26 : 799 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(799:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (hpos : 0 < 800) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 800)) (h69984 : 800 % 69984 ≠ 0) (h8 : 800 % 8 ≠ 0) (h26 : 800 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(800:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_801 (hpos : 0 < 801) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 801)) (h69984 : 801 % 69984 ≠ 0) (h8 : 801 % 8 ≠ 0) (h26 : 801 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(801:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_802 (hpos : 0 < 802) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 802)) (h69984 : 802 % 69984 ≠ 0) (h8 : 802 % 8 ≠ 0) (h26 : 802 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(802:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨115, 23, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hpos : 0 < 803) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 803)) (h69984 : 803 % 69984 ≠ 0) (h8 : 803 % 8 ≠ 0) (h26 : 803 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(803:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hpos : 0 < 804) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 804)) (h69984 : 804 % 69984 ≠ 0) (h8 : 804 % 8 ≠ 0) (h26 : 804 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(804:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨88, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (hpos : 0 < 805) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 805)) (h69984 : 805 % 69984 ≠ 0) (h8 : 805 % 8 ≠ 0) (h26 : 805 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(805:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 15, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (hpos : 0 < 806) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 806)) (h69984 : 806 % 69984 ≠ 0) (h8 : 806 % 8 ≠ 0) (h26 : 806 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(806:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hpos : 0 < 807) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 807)) (h69984 : 807 % 69984 ≠ 0) (h8 : 807 % 8 ≠ 0) (h26 : 807 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(807:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨32, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hpos : 0 < 808) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 808)) (h69984 : 808 % 69984 ≠ 0) (h8 : 808 % 8 ≠ 0) (h26 : 808 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(808:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_809 (hpos : 0 < 809) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 809)) (h69984 : 809 % 69984 ≠ 0) (h8 : 809 % 8 ≠ 0) (h26 : 809 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(809:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨105, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hpos : 0 < 810) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 810)) (h69984 : 810 % 69984 ≠ 0) (h8 : 810 % 8 ≠ 0) (h26 : 810 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(810:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨90, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hpos : 0 < 811) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 811)) (h69984 : 811 % 69984 ≠ 0) (h8 : 811 % 8 ≠ 0) (h26 : 811 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(811:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hpos : 0 < 812) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 812)) (h69984 : 812 % 69984 ≠ 0) (h8 : 812 % 8 ≠ 0) (h26 : 812 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(812:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (hpos : 0 < 813) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 813)) (h69984 : 813 % 69984 ≠ 0) (h8 : 813 % 8 ≠ 0) (h26 : 813 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(813:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (hpos : 0 < 814) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 814)) (h69984 : 814 % 69984 ≠ 0) (h8 : 814 % 8 ≠ 0) (h26 : 814 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(814:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hpos : 0 < 815) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 815)) (h69984 : 815 % 69984 ≠ 0) (h8 : 815 % 8 ≠ 0) (h26 : 815 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(815:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨104, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (hpos : 0 < 816) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 816)) (h69984 : 816 % 69984 ≠ 0) (h8 : 816 % 8 ≠ 0) (h26 : 816 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(816:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_817 (hpos : 0 < 817) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 817)) (h69984 : 817 % 69984 ≠ 0) (h8 : 817 % 8 ≠ 0) (h26 : 817 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(817:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (hpos : 0 < 818) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 818)) (h69984 : 818 % 69984 ≠ 0) (h8 : 818 % 8 ≠ 0) (h26 : 818 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(818:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hpos : 0 < 819) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 819)) (h69984 : 819 % 69984 ≠ 0) (h8 : 819 % 8 ≠ 0) (h26 : 819 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(819:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hpos : 0 < 820) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 820)) (h69984 : 820 % 69984 ≠ 0) (h8 : 820 % 8 ≠ 0) (h26 : 820 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(820:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hpos : 0 < 821) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 821)) (h69984 : 821 % 69984 ≠ 0) (h8 : 821 % 8 ≠ 0) (h26 : 821 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(821:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hpos : 0 < 822) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 822)) (h69984 : 822 % 69984 ≠ 0) (h8 : 822 % 8 ≠ 0) (h26 : 822 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(822:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨390, 53, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (hpos : 0 < 823) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 823)) (h69984 : 823 % 69984 ≠ 0) (h8 : 823 % 8 ≠ 0) (h26 : 823 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(823:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨236, 38, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hpos : 0 < 824) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 824)) (h69984 : 824 % 69984 ≠ 0) (h8 : 824 % 8 ≠ 0) (h26 : 824 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(824:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_825 (hpos : 0 < 825) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 825)) (h69984 : 825 % 69984 ≠ 0) (h8 : 825 % 8 ≠ 0) (h26 : 825 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(825:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (hpos : 0 < 826) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 826)) (h69984 : 826 % 69984 ≠ 0) (h8 : 826 % 8 ≠ 0) (h26 : 826 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(826:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1319, 39, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hpos : 0 < 827) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 827)) (h69984 : 827 % 69984 ≠ 0) (h8 : 827 % 8 ≠ 0) (h26 : 827 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(827:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_828 (hpos : 0 < 828) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 828)) (h69984 : 828 % 69984 ≠ 0) (h8 : 828 % 8 ≠ 0) (h26 : 828 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(828:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨114, 23, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (hpos : 0 < 829) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 829)) (h69984 : 829 % 69984 ≠ 0) (h8 : 829 % 8 ≠ 0) (h26 : 829 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(829:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨633, 59, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (hpos : 0 < 830) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 830)) (h69984 : 830 % 69984 ≠ 0) (h8 : 830 % 8 ≠ 0) (h26 : 830 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(830:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨133, 19, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hpos : 0 < 831) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 831)) (h69984 : 831 % 69984 ≠ 0) (h8 : 831 % 8 ≠ 0) (h26 : 831 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(831:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨259, 25, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (hpos : 0 < 832) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 832)) (h69984 : 832 % 69984 ≠ 0) (h8 : 832 % 8 ≠ 0) (h26 : 832 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(832:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_833 (hpos : 0 < 833) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 833)) (h69984 : 833 % 69984 ≠ 0) (h8 : 833 % 8 ≠ 0) (h26 : 833 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(833:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hpos : 0 < 834) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 834)) (h69984 : 834 % 69984 ≠ 0) (h8 : 834 % 8 ≠ 0) (h26 : 834 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(834:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨65, 15, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (hpos : 0 < 835) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 835)) (h69984 : 835 % 69984 ≠ 0) (h8 : 835 % 8 ≠ 0) (h26 : 835 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(835:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (hpos : 0 < 836) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 836)) (h69984 : 836 % 69984 ≠ 0) (h8 : 836 % 8 ≠ 0) (h26 : 836 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(836:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hpos : 0 < 837) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 837)) (h69984 : 837 % 69984 ≠ 0) (h8 : 837 % 8 ≠ 0) (h26 : 837 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(837:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨602, 31, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (hpos : 0 < 838) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 838)) (h69984 : 838 % 69984 ≠ 0) (h8 : 838 % 8 ≠ 0) (h26 : 838 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(838:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hpos : 0 < 839) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 839)) (h69984 : 839 % 69984 ≠ 0) (h8 : 839 % 8 ≠ 0) (h26 : 839 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(839:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hpos : 0 < 840) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 840)) (h69984 : 840 % 69984 ≠ 0) (h8 : 840 % 8 ≠ 0) (h26 : 840 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(840:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_841 (hpos : 0 < 841) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 841)) (h69984 : 841 % 69984 ≠ 0) (h8 : 841 % 8 ≠ 0) (h26 : 841 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(841:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (hpos : 0 < 842) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 842)) (h69984 : 842 % 69984 ≠ 0) (h8 : 842 % 8 ≠ 0) (h26 : 842 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(842:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨199, 7, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (hpos : 0 < 843) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 843)) (h69984 : 843 % 69984 ≠ 0) (h8 : 843 % 8 ≠ 0) (h26 : 843 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(843:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨138, 26, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hpos : 0 < 844) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 844)) (h69984 : 844 % 69984 ≠ 0) (h8 : 844 % 8 ≠ 0) (h26 : 844 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(844:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hpos : 0 < 845) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 845)) (h69984 : 845 % 69984 ≠ 0) (h8 : 845 % 8 ≠ 0) (h26 : 845 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(845:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (hpos : 0 < 846) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 846)) (h69984 : 846 % 69984 ≠ 0) (h8 : 846 % 8 ≠ 0) (h26 : 846 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(846:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨98, 13, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (hpos : 0 < 847) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 847)) (h69984 : 847 % 69984 ≠ 0) (h8 : 847 % 8 ≠ 0) (h26 : 847 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(847:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (hpos : 0 < 848) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 848)) (h69984 : 848 % 69984 ≠ 0) (h8 : 848 % 8 ≠ 0) (h26 : 848 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(848:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_849 (hpos : 0 < 849) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 849)) (h69984 : 849 % 69984 ≠ 0) (h8 : 849 % 8 ≠ 0) (h26 : 849 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(849:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (hpos : 0 < 850) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 850)) (h69984 : 850 % 69984 ≠ 0) (h8 : 850 % 8 ≠ 0) (h26 : 850 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(850:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (hpos : 0 < 851) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 851)) (h69984 : 851 % 69984 ≠ 0) (h8 : 851 % 8 ≠ 0) (h26 : 851 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(851:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (hpos : 0 < 852) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 852)) (h69984 : 852 % 69984 ≠ 0) (h8 : 852 % 8 ≠ 0) (h26 : 852 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(852:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨218, 36, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (hpos : 0 < 853) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 853)) (h69984 : 853 % 69984 ≠ 0) (h8 : 853 % 8 ≠ 0) (h26 : 853 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(853:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_854 (hpos : 0 < 854) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 854)) (h69984 : 854 % 69984 ≠ 0) (h8 : 854 % 8 ≠ 0) (h26 : 854 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(854:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hpos : 0 < 855) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 855)) (h69984 : 855 % 69984 ≠ 0) (h8 : 855 % 8 ≠ 0) (h26 : 855 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(855:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hpos : 0 < 856) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 856)) (h69984 : 856 % 69984 ≠ 0) (h8 : 856 % 8 ≠ 0) (h26 : 856 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(856:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_857 (hpos : 0 < 857) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 857)) (h69984 : 857 % 69984 ≠ 0) (h8 : 857 % 8 ≠ 0) (h26 : 857 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(857:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hpos : 0 < 858) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 858)) (h69984 : 858 % 69984 ≠ 0) (h8 : 858 % 8 ≠ 0) (h26 : 858 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(858:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (hpos : 0 < 859) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 859)) (h69984 : 859 % 69984 ≠ 0) (h8 : 859 % 8 ≠ 0) (h26 : 859 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(859:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (hpos : 0 < 860) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 860)) (h69984 : 860 % 69984 ≠ 0) (h8 : 860 % 8 ≠ 0) (h26 : 860 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(860:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hpos : 0 < 861) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 861)) (h69984 : 861 % 69984 ≠ 0) (h8 : 861 % 8 ≠ 0) (h26 : 861 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(861:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hpos : 0 < 862) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 862)) (h69984 : 862 % 69984 ≠ 0) (h8 : 862 % 8 ≠ 0) (h26 : 862 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(862:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (hpos : 0 < 863) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 863)) (h69984 : 863 % 69984 ≠ 0) (h8 : 863 % 8 ≠ 0) (h26 : 863 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(863:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 13, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hpos : 0 < 864) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 864)) (h69984 : 864 % 69984 ≠ 0) (h8 : 864 % 8 ≠ 0) (h26 : 864 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(864:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_865 (hpos : 0 < 865) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 865)) (h69984 : 865 % 69984 ≠ 0) (h8 : 865 % 8 ≠ 0) (h26 : 865 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(865:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨147, 2, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (hpos : 0 < 866) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 866)) (h69984 : 866 % 69984 ≠ 0) (h8 : 866 % 8 ≠ 0) (h26 : 866 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(866:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hpos : 0 < 867) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 867)) (h69984 : 867 % 69984 ≠ 0) (h8 : 867 % 8 ≠ 0) (h26 : 867 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(867:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨218, 36, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (hpos : 0 < 868) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 868)) (h69984 : 868 % 69984 ≠ 0) (h8 : 868 % 8 ≠ 0) (h26 : 868 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(868:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 8, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hpos : 0 < 869) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 869)) (h69984 : 869 % 69984 ≠ 0) (h8 : 869 % 8 ≠ 0) (h26 : 869 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(869:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hpos : 0 < 870) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 870)) (h69984 : 870 % 69984 ≠ 0) (h8 : 870 % 8 ≠ 0) (h26 : 870 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(870:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (hpos : 0 < 871) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 871)) (h69984 : 871 % 69984 ≠ 0) (h8 : 871 % 8 ≠ 0) (h26 : 871 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(871:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (hpos : 0 < 872) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 872)) (h69984 : 872 % 69984 ≠ 0) (h8 : 872 % 8 ≠ 0) (h26 : 872 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(872:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_873 (hpos : 0 < 873) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 873)) (h69984 : 873 % 69984 ≠ 0) (h8 : 873 % 8 ≠ 0) (h26 : 873 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(873:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (hpos : 0 < 874) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 874)) (h69984 : 874 % 69984 ≠ 0) (h8 : 874 % 8 ≠ 0) (h26 : 874 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(874:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨232, 29, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hpos : 0 < 875) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 875)) (h69984 : 875 % 69984 ≠ 0) (h8 : 875 % 8 ≠ 0) (h26 : 875 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(875:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (hpos : 0 < 876) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 876)) (h69984 : 876 % 69984 ≠ 0) (h8 : 876 % 8 ≠ 0) (h26 : 876 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(876:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hpos : 0 < 877) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 877)) (h69984 : 877 % 69984 ≠ 0) (h8 : 877 % 8 ≠ 0) (h26 : 877 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(877:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (hpos : 0 < 878) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 878)) (h69984 : 878 % 69984 ≠ 0) (h8 : 878 % 8 ≠ 0) (h26 : 878 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(878:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hpos : 0 < 879) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 879)) (h69984 : 879 % 69984 ≠ 0) (h8 : 879 % 8 ≠ 0) (h26 : 879 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(879:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_880 (hpos : 0 < 880) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 880)) (h69984 : 880 % 69984 ≠ 0) (h8 : 880 % 8 ≠ 0) (h26 : 880 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(880:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_881 (hpos : 0 < 881) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 881)) (h69984 : 881 % 69984 ≠ 0) (h8 : 881 % 8 ≠ 0) (h26 : 881 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(881:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hpos : 0 < 882) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 882)) (h69984 : 882 % 69984 ≠ 0) (h8 : 882 % 8 ≠ 0) (h26 : 882 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(882:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨112, 21, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (hpos : 0 < 883) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 883)) (h69984 : 883 % 69984 ≠ 0) (h8 : 883 % 8 ≠ 0) (h26 : 883 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(883:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (hpos : 0 < 884) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 884)) (h69984 : 884 % 69984 ≠ 0) (h8 : 884 % 8 ≠ 0) (h26 : 884 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(884:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨88, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hpos : 0 < 885) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 885)) (h69984 : 885 % 69984 ≠ 0) (h8 : 885 % 8 ≠ 0) (h26 : 885 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(885:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10029, 395, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (hpos : 0 < 886) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 886)) (h69984 : 886 % 69984 ≠ 0) (h8 : 886 % 8 ≠ 0) (h26 : 886 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(886:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (hpos : 0 < 887) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 887)) (h69984 : 887 % 69984 ≠ 0) (h8 : 887 % 8 ≠ 0) (h26 : 887 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(887:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨102, 21, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hpos : 0 < 888) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 888)) (h69984 : 888 % 69984 ≠ 0) (h8 : 888 % 8 ≠ 0) (h26 : 888 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(888:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_889 (hpos : 0 < 889) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 889)) (h69984 : 889 % 69984 ≠ 0) (h8 : 889 % 8 ≠ 0) (h26 : 889 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(889:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (hpos : 0 < 890) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 890)) (h69984 : 890 % 69984 ≠ 0) (h8 : 890 % 8 ≠ 0) (h26 : 890 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(890:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨73, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (hpos : 0 < 891) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 891)) (h69984 : 891 % 69984 ≠ 0) (h8 : 891 % 8 ≠ 0) (h26 : 891 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(891:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hpos : 0 < 892) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 892)) (h69984 : 892 % 69984 ≠ 0) (h8 : 892 % 8 ≠ 0) (h26 : 892 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(892:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (hpos : 0 < 893) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 893)) (h69984 : 893 % 69984 ≠ 0) (h8 : 893 % 8 ≠ 0) (h26 : 893 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(893:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨106, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hpos : 0 < 894) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 894)) (h69984 : 894 % 69984 ≠ 0) (h8 : 894 % 8 ≠ 0) (h26 : 894 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(894:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨371, 51, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (hpos : 0 < 895) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 895)) (h69984 : 895 % 69984 ≠ 0) (h8 : 895 % 8 ≠ 0) (h26 : 895 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(895:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (hpos : 0 < 896) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 896)) (h69984 : 896 % 69984 ≠ 0) (h8 : 896 % 8 ≠ 0) (h26 : 896 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(896:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_897 (hpos : 0 < 897) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 897)) (h69984 : 897 % 69984 ≠ 0) (h8 : 897 % 8 ≠ 0) (h26 : 897 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(897:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (hpos : 0 < 898) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 898)) (h69984 : 898 % 69984 ≠ 0) (h8 : 898 % 8 ≠ 0) (h26 : 898 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(898:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hpos : 0 < 899) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 899)) (h69984 : 899 % 69984 ≠ 0) (h8 : 899 % 8 ≠ 0) (h26 : 899 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(899:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (hpos : 0 < 900) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 900)) (h69984 : 900 % 69984 ≠ 0) (h8 : 900 % 8 ≠ 0) (h26 : 900 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(900:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_751 h0 h1 h2 h3 h4
  · exact exists_752 h0 h1 h2 h3 h4
  · exact exists_753 h0 h1 h2 h3 h4
  · exact exists_754 h0 h1 h2 h3 h4
  · exact exists_755 h0 h1 h2 h3 h4
  · exact exists_756 h0 h1 h2 h3 h4
  · exact exists_757 h0 h1 h2 h3 h4
  · exact exists_758 h0 h1 h2 h3 h4
  · exact exists_759 h0 h1 h2 h3 h4
  · exact exists_760 h0 h1 h2 h3 h4
  · exact exists_761 h0 h1 h2 h3 h4
  · exact exists_762 h0 h1 h2 h3 h4
  · exact exists_763 h0 h1 h2 h3 h4
  · exact exists_764 h0 h1 h2 h3 h4
  · exact exists_765 h0 h1 h2 h3 h4
  · exact exists_766 h0 h1 h2 h3 h4
  · exact exists_767 h0 h1 h2 h3 h4
  · exact exists_768 h0 h1 h2 h3 h4
  · exact exists_769 h0 h1 h2 h3 h4
  · exact exists_770 h0 h1 h2 h3 h4
  · exact exists_771 h0 h1 h2 h3 h4
  · exact exists_772 h0 h1 h2 h3 h4
  · exact exists_773 h0 h1 h2 h3 h4
  · exact exists_774 h0 h1 h2 h3 h4
  · exact exists_775 h0 h1 h2 h3 h4
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_776 h0 h1 h2 h3 h4
  · exact exists_777 h0 h1 h2 h3 h4
  · exact exists_778 h0 h1 h2 h3 h4
  · exact exists_779 h0 h1 h2 h3 h4
  · exact exists_780 h0 h1 h2 h3 h4
  · exact exists_781 h0 h1 h2 h3 h4
  · exact exists_782 h0 h1 h2 h3 h4
  · exact exists_783 h0 h1 h2 h3 h4
  · exact exists_784 h0 h1 h2 h3 h4
  · exact exists_785 h0 h1 h2 h3 h4
  · exact exists_786 h0 h1 h2 h3 h4
  · exact exists_787 h0 h1 h2 h3 h4
  · exact exists_788 h0 h1 h2 h3 h4
  · exact exists_789 h0 h1 h2 h3 h4
  · exact exists_790 h0 h1 h2 h3 h4
  · exact exists_791 h0 h1 h2 h3 h4
  · exact exists_792 h0 h1 h2 h3 h4
  · exact exists_793 h0 h1 h2 h3 h4
  · exact exists_794 h0 h1 h2 h3 h4
  · exact exists_795 h0 h1 h2 h3 h4
  · exact exists_796 h0 h1 h2 h3 h4
  · exact exists_797 h0 h1 h2 h3 h4
  · exact exists_798 h0 h1 h2 h3 h4
  · exact exists_799 h0 h1 h2 h3 h4
  · exact exists_800 h0 h1 h2 h3 h4
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_801 h0 h1 h2 h3 h4
  · exact exists_802 h0 h1 h2 h3 h4
  · exact exists_803 h0 h1 h2 h3 h4
  · exact exists_804 h0 h1 h2 h3 h4
  · exact exists_805 h0 h1 h2 h3 h4
  · exact exists_806 h0 h1 h2 h3 h4
  · exact exists_807 h0 h1 h2 h3 h4
  · exact exists_808 h0 h1 h2 h3 h4
  · exact exists_809 h0 h1 h2 h3 h4
  · exact exists_810 h0 h1 h2 h3 h4
  · exact exists_811 h0 h1 h2 h3 h4
  · exact exists_812 h0 h1 h2 h3 h4
  · exact exists_813 h0 h1 h2 h3 h4
  · exact exists_814 h0 h1 h2 h3 h4
  · exact exists_815 h0 h1 h2 h3 h4
  · exact exists_816 h0 h1 h2 h3 h4
  · exact exists_817 h0 h1 h2 h3 h4
  · exact exists_818 h0 h1 h2 h3 h4
  · exact exists_819 h0 h1 h2 h3 h4
  · exact exists_820 h0 h1 h2 h3 h4
  · exact exists_821 h0 h1 h2 h3 h4
  · exact exists_822 h0 h1 h2 h3 h4
  · exact exists_823 h0 h1 h2 h3 h4
  · exact exists_824 h0 h1 h2 h3 h4
  · exact exists_825 h0 h1 h2 h3 h4
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_826 h0 h1 h2 h3 h4
  · exact exists_827 h0 h1 h2 h3 h4
  · exact exists_828 h0 h1 h2 h3 h4
  · exact exists_829 h0 h1 h2 h3 h4
  · exact exists_830 h0 h1 h2 h3 h4
  · exact exists_831 h0 h1 h2 h3 h4
  · exact exists_832 h0 h1 h2 h3 h4
  · exact exists_833 h0 h1 h2 h3 h4
  · exact exists_834 h0 h1 h2 h3 h4
  · exact exists_835 h0 h1 h2 h3 h4
  · exact exists_836 h0 h1 h2 h3 h4
  · exact exists_837 h0 h1 h2 h3 h4
  · exact exists_838 h0 h1 h2 h3 h4
  · exact exists_839 h0 h1 h2 h3 h4
  · exact exists_840 h0 h1 h2 h3 h4
  · exact exists_841 h0 h1 h2 h3 h4
  · exact exists_842 h0 h1 h2 h3 h4
  · exact exists_843 h0 h1 h2 h3 h4
  · exact exists_844 h0 h1 h2 h3 h4
  · exact exists_845 h0 h1 h2 h3 h4
  · exact exists_846 h0 h1 h2 h3 h4
  · exact exists_847 h0 h1 h2 h3 h4
  · exact exists_848 h0 h1 h2 h3 h4
  · exact exists_849 h0 h1 h2 h3 h4
  · exact exists_850 h0 h1 h2 h3 h4
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_851 h0 h1 h2 h3 h4
  · exact exists_852 h0 h1 h2 h3 h4
  · exact exists_853 h0 h1 h2 h3 h4
  · exact exists_854 h0 h1 h2 h3 h4
  · exact exists_855 h0 h1 h2 h3 h4
  · exact exists_856 h0 h1 h2 h3 h4
  · exact exists_857 h0 h1 h2 h3 h4
  · exact exists_858 h0 h1 h2 h3 h4
  · exact exists_859 h0 h1 h2 h3 h4
  · exact exists_860 h0 h1 h2 h3 h4
  · exact exists_861 h0 h1 h2 h3 h4
  · exact exists_862 h0 h1 h2 h3 h4
  · exact exists_863 h0 h1 h2 h3 h4
  · exact exists_864 h0 h1 h2 h3 h4
  · exact exists_865 h0 h1 h2 h3 h4
  · exact exists_866 h0 h1 h2 h3 h4
  · exact exists_867 h0 h1 h2 h3 h4
  · exact exists_868 h0 h1 h2 h3 h4
  · exact exists_869 h0 h1 h2 h3 h4
  · exact exists_870 h0 h1 h2 h3 h4
  · exact exists_871 h0 h1 h2 h3 h4
  · exact exists_872 h0 h1 h2 h3 h4
  · exact exists_873 h0 h1 h2 h3 h4
  · exact exists_874 h0 h1 h2 h3 h4
  · exact exists_875 h0 h1 h2 h3 h4
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_876 h0 h1 h2 h3 h4
  · exact exists_877 h0 h1 h2 h3 h4
  · exact exists_878 h0 h1 h2 h3 h4
  · exact exists_879 h0 h1 h2 h3 h4
  · exact exists_880 h0 h1 h2 h3 h4
  · exact exists_881 h0 h1 h2 h3 h4
  · exact exists_882 h0 h1 h2 h3 h4
  · exact exists_883 h0 h1 h2 h3 h4
  · exact exists_884 h0 h1 h2 h3 h4
  · exact exists_885 h0 h1 h2 h3 h4
  · exact exists_886 h0 h1 h2 h3 h4
  · exact exists_887 h0 h1 h2 h3 h4
  · exact exists_888 h0 h1 h2 h3 h4
  · exact exists_889 h0 h1 h2 h3 h4
  · exact exists_890 h0 h1 h2 h3 h4
  · exact exists_891 h0 h1 h2 h3 h4
  · exact exists_892 h0 h1 h2 h3 h4
  · exact exists_893 h0 h1 h2 h3 h4
  · exact exists_894 h0 h1 h2 h3 h4
  · exact exists_895 h0 h1 h2 h3 h4
  · exact exists_896 h0 h1 h2 h3 h4
  · exact exists_897 h0 h1 h2 h3 h4
  · exact exists_898 h0 h1 h2 h3 h4
  · exact exists_899 h0 h1 h2 h3 h4
  · exact exists_900 h0 h1 h2 h3 h4

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1 h2 h3 h4
  exact block_876_900 n h876 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 900 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0 a1 a2 a3 a4
  · exact h2 n (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
