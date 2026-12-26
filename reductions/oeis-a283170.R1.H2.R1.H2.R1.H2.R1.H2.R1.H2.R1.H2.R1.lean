import OMAReductions.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283170.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 (hc : ¬ (16 ∣ 751)) : ∃ a t b s : ℤ, 10 * (751 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hc : ¬ (16 ∣ 752)) : ∃ a t b s : ℤ, 10 * (752 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_753 (hc : ¬ (16 ∣ 753)) : ∃ a t b s : ℤ, 10 * (753 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-2 : ℤ), (-28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hc : ¬ (16 ∣ 754)) : ∃ a t b s : ℤ, 10 * (754 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (hc : ¬ (16 ∣ 755)) : ∃ a t b s : ℤ, 10 * (755 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hc : ¬ (16 ∣ 756)) : ∃ a t b s : ℤ, 10 * (756 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-4 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (hc : ¬ (16 ∣ 757)) : ∃ a t b s : ℤ, 10 * (757 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hc : ¬ (16 ∣ 758)) : ∃ a t b s : ℤ, 10 * (758 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (hc : ¬ (16 ∣ 759)) : ∃ a t b s : ℤ, 10 * (759 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hc : ¬ (16 ∣ 760)) : ∃ a t b s : ℤ, 10 * (760 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-52 : ℤ), (-2 : ℤ), (-28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (hc : ¬ (16 ∣ 761)) : ∃ a t b s : ℤ, 10 * (761 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hc : ¬ (16 ∣ 762)) : ∃ a t b s : ℤ, 10 * (762 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (hc : ¬ (16 ∣ 763)) : ∃ a t b s : ℤ, 10 * (763 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hc : ¬ (16 ∣ 764)) : ∃ a t b s : ℤ, 10 * (764 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (hc : ¬ (16 ∣ 765)) : ∃ a t b s : ℤ, 10 * (765 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hc : ¬ (16 ∣ 766)) : ∃ a t b s : ℤ, 10 * (766 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (hc : ¬ (16 ∣ 767)) : ∃ a t b s : ℤ, 10 * (767 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hc : ¬ (16 ∣ 768)) : ∃ a t b s : ℤ, 10 * (768 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_769 (hc : ¬ (16 ∣ 769)) : ∃ a t b s : ℤ, 10 * (769 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hc : ¬ (16 ∣ 770)) : ∃ a t b s : ℤ, 10 * (770 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (hc : ¬ (16 ∣ 771)) : ∃ a t b s : ℤ, 10 * (771 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-7 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (hc : ¬ (16 ∣ 772)) : ∃ a t b s : ℤ, 10 * (772 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-58 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (hc : ¬ (16 ∣ 773)) : ∃ a t b s : ℤ, 10 * (773 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hc : ¬ (16 ∣ 774)) : ∃ a t b s : ℤ, 10 * (774 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (hc : ¬ (16 ∣ 775)) : ∃ a t b s : ℤ, 10 * (775 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (hc : ¬ (16 ∣ 776)) : ∃ a t b s : ℤ, 10 * (776 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (hc : ¬ (16 ∣ 777)) : ∃ a t b s : ℤ, 10 * (777 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hc : ¬ (16 ∣ 778)) : ∃ a t b s : ℤ, 10 * (778 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hc : ¬ (16 ∣ 779)) : ∃ a t b s : ℤ, 10 * (779 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-3 : ℤ), (-43 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hc : ¬ (16 ∣ 780)) : ∃ a t b s : ℤ, 10 * (780 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-58 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (hc : ¬ (16 ∣ 781)) : ∃ a t b s : ℤ, 10 * (781 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (hc : ¬ (16 ∣ 782)) : ∃ a t b s : ℤ, 10 * (782 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (hc : ¬ (16 ∣ 783)) : ∃ a t b s : ℤ, 10 * (783 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (hc : ¬ (16 ∣ 784)) : ∃ a t b s : ℤ, 10 * (784 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_785 (hc : ¬ (16 ∣ 785)) : ∃ a t b s : ℤ, 10 * (785 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hc : ¬ (16 ∣ 786)) : ∃ a t b s : ℤ, 10 * (786 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (hc : ¬ (16 ∣ 787)) : ∃ a t b s : ℤ, 10 * (787 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hc : ¬ (16 ∣ 788)) : ∃ a t b s : ℤ, 10 * (788 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-4 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hc : ¬ (16 ∣ 789)) : ∃ a t b s : ℤ, 10 * (789 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (hc : ¬ (16 ∣ 790)) : ∃ a t b s : ℤ, 10 * (790 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (hc : ¬ (16 ∣ 791)) : ∃ a t b s : ℤ, 10 * (791 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hc : ¬ (16 ∣ 792)) : ∃ a t b s : ℤ, 10 * (792 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-72 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (hc : ¬ (16 ∣ 793)) : ∃ a t b s : ℤ, 10 * (793 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (hc : ¬ (16 ∣ 794)) : ∃ a t b s : ℤ, 10 * (794 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (hc : ¬ (16 ∣ 795)) : ∃ a t b s : ℤ, 10 * (795 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hc : ¬ (16 ∣ 796)) : ∃ a t b s : ℤ, 10 * (796 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-62 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (hc : ¬ (16 ∣ 797)) : ∃ a t b s : ℤ, 10 * (797 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hc : ¬ (16 ∣ 798)) : ∃ a t b s : ℤ, 10 * (798 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (hc : ¬ (16 ∣ 799)) : ∃ a t b s : ℤ, 10 * (799 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (hc : ¬ (16 ∣ 800)) : ∃ a t b s : ℤ, 10 * (800 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_801 (hc : ¬ (16 ∣ 801)) : ∃ a t b s : ℤ, 10 * (801 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (hc : ¬ (16 ∣ 802)) : ∃ a t b s : ℤ, 10 * (802 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hc : ¬ (16 ∣ 803)) : ∃ a t b s : ℤ, 10 * (803 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hc : ¬ (16 ∣ 804)) : ∃ a t b s : ℤ, 10 * (804 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-58 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (hc : ¬ (16 ∣ 805)) : ∃ a t b s : ℤ, 10 * (805 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (hc : ¬ (16 ∣ 806)) : ∃ a t b s : ℤ, 10 * (806 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hc : ¬ (16 ∣ 807)) : ∃ a t b s : ℤ, 10 * (807 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hc : ¬ (16 ∣ 808)) : ∃ a t b s : ℤ, 10 * (808 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-52 : ℤ), (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (hc : ¬ (16 ∣ 809)) : ∃ a t b s : ℤ, 10 * (809 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hc : ¬ (16 ∣ 810)) : ∃ a t b s : ℤ, 10 * (810 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hc : ¬ (16 ∣ 811)) : ∃ a t b s : ℤ, 10 * (811 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-7 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hc : ¬ (16 ∣ 812)) : ∃ a t b s : ℤ, 10 * (812 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-78 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (hc : ¬ (16 ∣ 813)) : ∃ a t b s : ℤ, 10 * (813 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (hc : ¬ (16 ∣ 814)) : ∃ a t b s : ℤ, 10 * (814 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hc : ¬ (16 ∣ 815)) : ∃ a t b s : ℤ, 10 * (815 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (hc : ¬ (16 ∣ 816)) : ∃ a t b s : ℤ, 10 * (816 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_817 (hc : ¬ (16 ∣ 817)) : ∃ a t b s : ℤ, 10 * (817 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (hc : ¬ (16 ∣ 818)) : ∃ a t b s : ℤ, 10 * (818 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hc : ¬ (16 ∣ 819)) : ∃ a t b s : ℤ, 10 * (819 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hc : ¬ (16 ∣ 820)) : ∃ a t b s : ℤ, 10 * (820 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-8 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hc : ¬ (16 ∣ 821)) : ∃ a t b s : ℤ, 10 * (821 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hc : ¬ (16 ∣ 822)) : ∃ a t b s : ℤ, 10 * (822 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (hc : ¬ (16 ∣ 823)) : ∃ a t b s : ℤ, 10 * (823 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hc : ¬ (16 ∣ 824)) : ∃ a t b s : ℤ, 10 * (824 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-52 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (hc : ¬ (16 ∣ 825)) : ∃ a t b s : ℤ, 10 * (825 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (hc : ¬ (16 ∣ 826)) : ∃ a t b s : ℤ, 10 * (826 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hc : ¬ (16 ∣ 827)) : ∃ a t b s : ℤ, 10 * (827 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-4 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (hc : ¬ (16 ∣ 828)) : ∃ a t b s : ℤ, 10 * (828 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-6 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (hc : ¬ (16 ∣ 829)) : ∃ a t b s : ℤ, 10 * (829 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (hc : ¬ (16 ∣ 830)) : ∃ a t b s : ℤ, 10 * (830 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hc : ¬ (16 ∣ 831)) : ∃ a t b s : ℤ, 10 * (831 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-4 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (hc : ¬ (16 ∣ 832)) : ∃ a t b s : ℤ, 10 * (832 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_833 (hc : ¬ (16 ∣ 833)) : ∃ a t b s : ℤ, 10 * (833 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hc : ¬ (16 ∣ 834)) : ∃ a t b s : ℤ, 10 * (834 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (hc : ¬ (16 ∣ 835)) : ∃ a t b s : ℤ, 10 * (835 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (hc : ¬ (16 ∣ 836)) : ∃ a t b s : ℤ, 10 * (836 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-58 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hc : ¬ (16 ∣ 837)) : ∃ a t b s : ℤ, 10 * (837 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (hc : ¬ (16 ∣ 838)) : ∃ a t b s : ℤ, 10 * (838 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hc : ¬ (16 ∣ 839)) : ∃ a t b s : ℤ, 10 * (839 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hc : ¬ (16 ∣ 840)) : ∃ a t b s : ℤ, 10 * (840 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-8 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (hc : ¬ (16 ∣ 841)) : ∃ a t b s : ℤ, 10 * (841 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (hc : ¬ (16 ∣ 842)) : ∃ a t b s : ℤ, 10 * (842 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (hc : ¬ (16 ∣ 843)) : ∃ a t b s : ℤ, 10 * (843 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-4 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hc : ¬ (16 ∣ 844)) : ∃ a t b s : ℤ, 10 * (844 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-4 : ℤ), (-82 : ℤ), (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hc : ¬ (16 ∣ 845)) : ∃ a t b s : ℤ, 10 * (845 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (hc : ¬ (16 ∣ 846)) : ∃ a t b s : ℤ, 10 * (846 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (hc : ¬ (16 ∣ 847)) : ∃ a t b s : ℤ, 10 * (847 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (hc : ¬ (16 ∣ 848)) : ∃ a t b s : ℤ, 10 * (848 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_849 (hc : ¬ (16 ∣ 849)) : ∃ a t b s : ℤ, 10 * (849 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (hc : ¬ (16 ∣ 850)) : ∃ a t b s : ℤ, 10 * (850 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (hc : ¬ (16 ∣ 851)) : ∃ a t b s : ℤ, 10 * (851 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (hc : ¬ (16 ∣ 852)) : ∃ a t b s : ℤ, 10 * (852 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-8 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (hc : ¬ (16 ∣ 853)) : ∃ a t b s : ℤ, 10 * (853 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hc : ¬ (16 ∣ 854)) : ∃ a t b s : ℤ, 10 * (854 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hc : ¬ (16 ∣ 855)) : ∃ a t b s : ℤ, 10 * (855 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-4 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hc : ¬ (16 ∣ 856)) : ∃ a t b s : ℤ, 10 * (856 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-72 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hc : ¬ (16 ∣ 857)) : ∃ a t b s : ℤ, 10 * (857 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hc : ¬ (16 ∣ 858)) : ∃ a t b s : ℤ, 10 * (858 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (hc : ¬ (16 ∣ 859)) : ∃ a t b s : ℤ, 10 * (859 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (hc : ¬ (16 ∣ 860)) : ∃ a t b s : ℤ, 10 * (860 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-6 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hc : ¬ (16 ∣ 861)) : ∃ a t b s : ℤ, 10 * (861 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-7 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hc : ¬ (16 ∣ 862)) : ∃ a t b s : ℤ, 10 * (862 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-37 : ℤ), (-5 : ℤ), (65 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (hc : ¬ (16 ∣ 863)) : ∃ a t b s : ℤ, 10 * (863 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hc : ¬ (16 ∣ 864)) : ∃ a t b s : ℤ, 10 * (864 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_865 (hc : ¬ (16 ∣ 865)) : ∃ a t b s : ℤ, 10 * (865 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (hc : ¬ (16 ∣ 866)) : ∃ a t b s : ℤ, 10 * (866 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hc : ¬ (16 ∣ 867)) : ∃ a t b s : ℤ, 10 * (867 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (hc : ¬ (16 ∣ 868)) : ∃ a t b s : ℤ, 10 * (868 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-8 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hc : ¬ (16 ∣ 869)) : ∃ a t b s : ℤ, 10 * (869 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-7 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hc : ¬ (16 ∣ 870)) : ∃ a t b s : ℤ, 10 * (870 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (hc : ¬ (16 ∣ 871)) : ∃ a t b s : ℤ, 10 * (871 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (hc : ¬ (16 ∣ 872)) : ∃ a t b s : ℤ, 10 * (872 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-48 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (hc : ¬ (16 ∣ 873)) : ∃ a t b s : ℤ, 10 * (873 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (hc : ¬ (16 ∣ 874)) : ∃ a t b s : ℤ, 10 * (874 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hc : ¬ (16 ∣ 875)) : ∃ a t b s : ℤ, 10 * (875 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-4 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (hc : ¬ (16 ∣ 876)) : ∃ a t b s : ℤ, 10 * (876 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-58 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hc : ¬ (16 ∣ 877)) : ∃ a t b s : ℤ, 10 * (877 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (hc : ¬ (16 ∣ 878)) : ∃ a t b s : ℤ, 10 * (878 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hc : ¬ (16 ∣ 879)) : ∃ a t b s : ℤ, 10 * (879 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-4 : ℤ), (38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (hc : ¬ (16 ∣ 880)) : ∃ a t b s : ℤ, 10 * (880 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_881 (hc : ¬ (16 ∣ 881)) : ∃ a t b s : ℤ, 10 * (881 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-13 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hc : ¬ (16 ∣ 882)) : ∃ a t b s : ℤ, 10 * (882 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (hc : ¬ (16 ∣ 883)) : ∃ a t b s : ℤ, 10 * (883 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (hc : ¬ (16 ∣ 884)) : ∃ a t b s : ℤ, 10 * (884 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-8 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hc : ¬ (16 ∣ 885)) : ∃ a t b s : ℤ, 10 * (885 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (hc : ¬ (16 ∣ 886)) : ∃ a t b s : ℤ, 10 * (886 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-47 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (hc : ¬ (16 ∣ 887)) : ∃ a t b s : ℤ, 10 * (887 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-6 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hc : ¬ (16 ∣ 888)) : ∃ a t b s : ℤ, 10 * (888 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-52 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (hc : ¬ (16 ∣ 889)) : ∃ a t b s : ℤ, 10 * (889 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (hc : ¬ (16 ∣ 890)) : ∃ a t b s : ℤ, 10 * (890 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (hc : ¬ (16 ∣ 891)) : ∃ a t b s : ℤ, 10 * (891 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-27 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hc : ¬ (16 ∣ 892)) : ∃ a t b s : ℤ, 10 * (892 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-6 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (hc : ¬ (16 ∣ 893)) : ∃ a t b s : ℤ, 10 * (893 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-17 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hc : ¬ (16 ∣ 894)) : ∃ a t b s : ℤ, 10 * (894 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-23 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (hc : ¬ (16 ∣ 895)) : ∃ a t b s : ℤ, 10 * (895 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-33 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (hc : ¬ (16 ∣ 896)) : ∃ a t b s : ℤ, 10 * (896 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_897 (hc : ¬ (16 ∣ 897)) : ∃ a t b s : ℤ, 10 * (897 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-37 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (hc : ¬ (16 ∣ 898)) : ∃ a t b s : ℤ, 10 * (898 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-3 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hc : ¬ (16 ∣ 899)) : ∃ a t b s : ℤ, 10 * (899 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-9 : ℤ), (-43 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (hc : ¬ (16 ∣ 900)) : ∃ a t b s : ℤ, 10 * (900 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-8 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  interval_cases n
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  exact block_876_900 n h876 hN h0

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

def H2 : Prop := ∀ n : ℕ, 900 < n → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
