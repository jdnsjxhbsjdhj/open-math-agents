import OMAReductions.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA262880.conjecture_1.R1.H2.R1.H4.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1_H2_R1

private theorem exists_751 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 751 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 751 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 751 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_752 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 752 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 752 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 752 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_753 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 753 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 753 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 753 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 9, 1, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_754 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 754 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 754 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 754 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 0, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_755 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 755 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 755 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 755 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 35 5 (by decide))
private theorem exists_756 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 756 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 756 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 756 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨14, 5, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_757 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 757 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 757 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 757 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 7 9 (by decide))
private theorem exists_758 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 758 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 758 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 758 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 0, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_759 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 759 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 759 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 759 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_760 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 760 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 760 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 760 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 9, 0, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_761 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 761 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 761 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 761 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 9, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_762 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 762 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 762 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 762 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_763 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 763 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 763 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 763 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 0, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_764 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 764 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 764 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 764 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 9, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_765 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 765 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 765 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 765 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 8 9 (by decide))
private theorem exists_766 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 766 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 766 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 766 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_767 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 767 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 767 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 767 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 37 4 (by decide))
private theorem exists_768 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 768 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 768 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 768 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 38 3 (by decide))
private theorem exists_769 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 769 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 769 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 769 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_770 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 770 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 770 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 770 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_771 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 771 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 771 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 771 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_772 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 772 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 772 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 772 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_773 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 773 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 773 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 773 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_774 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 774 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 774 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 774 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 9 9 (by decide))
private theorem exists_775 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 775 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 775 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 775 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 5, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_776 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 776 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 776 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 776 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_777 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 777 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 777 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 777 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 33 6 (by decide))
private theorem exists_778 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 778 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 778 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 778 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 7 (by decide))
private theorem exists_779 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 779 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 779 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 779 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_780 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 780 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 780 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 780 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 39 0 (by decide))
private theorem exists_781 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 781 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 781 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 781 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 39 1 (by decide))
private theorem exists_782 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 782 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 782 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 782 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 9, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_783 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 783 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 783 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 783 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_784 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 784 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 784 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 784 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 10 9 (by decide))
private theorem exists_785 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 785 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 785 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 785 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_786 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 786 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 786 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 786 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 1, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_787 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 787 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 787 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 787 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_788 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 788 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 788 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 788 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 8 (by decide))
private theorem exists_789 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 789 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 789 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 789 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_790 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 790 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 790 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 790 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 3, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_791 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 791 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 791 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 791 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 36 5 (by decide))
private theorem exists_792 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 792 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 792 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 792 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 8, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_793 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 793 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 793 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 793 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 2, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_794 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 794 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 794 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 794 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 1, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_795 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 795 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 795 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 795 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 11 9 (by decide))
private theorem exists_796 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 796 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 796 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 796 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 8, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_797 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 797 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 797 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 797 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_798 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 798 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 798 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 798 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_799 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 799 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 799 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 799 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_800 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 800 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 800 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 800 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_801 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 801 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 801 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 801 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 8, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_802 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 802 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 802 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 802 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_803 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 803 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 803 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 803 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 3, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_804 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 804 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 804 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 804 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 8, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_805 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 805 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 805 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 805 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 38 4 (by decide))
private theorem exists_806 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 806 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 806 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 806 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 6, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_807 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 807 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 807 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 807 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 12 9 (by decide))
private theorem exists_808 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 808 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 808 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 808 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 30 7 (by decide))
private theorem exists_809 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 809 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 809 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 809 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨11, 9, 1, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_810 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 810 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 810 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 810 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_811 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 811 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 811 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 811 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 34 6 (by decide))
private theorem exists_812 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 812 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 812 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 812 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 8 (by decide))
private theorem exists_813 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 813 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 813 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 813 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_814 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 814 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 814 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 814 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_815 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 815 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 815 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 815 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_816 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 816 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 816 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 816 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 9, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_817 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 817 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 817 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 817 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_818 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 818 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 818 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 818 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_819 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 819 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 819 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 819 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 9, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_820 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 820 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 820 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 820 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp2; exact absurd (by norm_num) (hp1 3 (by decide))
private theorem exists_821 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 821 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 821 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 821 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 40 1 (by decide))
private theorem exists_822 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 822 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 822 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 822 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 4, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_823 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 823 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 823 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 823 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 9, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_824 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 824 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 824 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 824 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 8, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_825 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 825 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 825 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 825 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 3, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_826 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 826 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 826 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 826 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 1, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_827 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 827 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 827 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 827 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 4, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_828 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 828 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 828 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 828 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 37 5 (by decide))
private theorem exists_829 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 829 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 829 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 829 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 8, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_830 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 830 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 830 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 830 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 9, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_831 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 831 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 831 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 831 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 8, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_832 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 832 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 832 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 832 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 6, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_833 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 833 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 833 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 833 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 4, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_834 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 834 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 834 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 834 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 14 9 (by decide))
private theorem exists_835 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 835 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 835 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 835 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_836 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 836 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 836 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 836 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨11, 0, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_837 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 837 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 837 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 837 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 25 8 (by decide))
private theorem exists_838 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 838 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 838 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 838 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_839 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 839 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 839 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 839 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 31 7 (by decide))
private theorem exists_840 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 840 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 840 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 840 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 9, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_841 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 841 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 841 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 841 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 9, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_842 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 842 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 842 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 842 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_843 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 843 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 843 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 843 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 9, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_844 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 844 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 844 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 844 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 39 4 (by decide))
private theorem exists_845 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 845 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 845 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 845 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 9, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_846 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 846 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 846 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 846 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 35 6 (by decide))
private theorem exists_847 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 847 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 847 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 847 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 40 3 (by decide))
private theorem exists_848 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 848 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 848 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 848 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_849 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 849 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 849 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 849 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 15 9 (by decide))
private theorem exists_850 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 850 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 850 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 850 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 9, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_851 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 851 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 851 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 851 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_852 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 852 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 852 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 852 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 9, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_853 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 853 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 853 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 853 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 9, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_854 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 854 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 854 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 854 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_855 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 855 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 855 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 855 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 4, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_856 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 856 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 856 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 856 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_857 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 857 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 857 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 857 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_858 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 858 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 858 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 858 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 8, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_859 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 859 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 859 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 859 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_860 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 860 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 860 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 860 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨12, 8, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_861 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 861 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 861 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 861 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 41 0 (by decide))
private theorem exists_862 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 862 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 862 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 862 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 41 1 (by decide))
private theorem exists_863 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 863 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 863 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 863 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 26 8 (by decide))
private theorem exists_864 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 864 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 864 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 864 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 7, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_865 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 865 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 865 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 865 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 16 9 (by decide))
private theorem exists_866 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 866 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 866 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 866 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 38 5 (by decide))
private theorem exists_867 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 867 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 867 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 867 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_868 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 868 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 868 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 868 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_869 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 869 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 869 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 869 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 41 2 (by decide))
private theorem exists_870 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 870 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 870 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 870 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_871 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 871 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 871 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 871 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 32 7 (by decide))
private theorem exists_872 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 872 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 872 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 872 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_873 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 873 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 873 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 873 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_874 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 874 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 874 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 874 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_875 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 875 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 875 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 875 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_876 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 876 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 876 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 876 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_877 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 877 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 877 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 877 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_878 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 878 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 878 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 878 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_879 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 879 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 879 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 879 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 5, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_880 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 880 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 880 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 880 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 0, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_881 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 881 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 881 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 881 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_882 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 882 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 882 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 882 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 17 9 (by decide))
private theorem exists_883 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 883 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 883 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 883 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_884 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 884 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 884 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 884 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 40 4 (by decide))
private theorem exists_885 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 885 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 885 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 885 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_886 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 886 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 886 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 886 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 1, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_887 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 887 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 887 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 887 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 2, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_888 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 888 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 888 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 888 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 41 3 (by decide))
private theorem exists_889 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 889 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 889 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 889 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_890 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 890 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 890 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 890 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 27 8 (by decide))
private theorem exists_891 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 891 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 891 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 891 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_892 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 892 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 892 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 892 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_893 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 893 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 893 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 893 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_894 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 894 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 894 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 894 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_895 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 895 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 895 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 895 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 0, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_896 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 896 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 896 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 896 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_897 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 897 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 897 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 897 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_898 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 898 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 898 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 898 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_899 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 899 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 899 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 899 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_900 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 900 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 900 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 900 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 18 9 (by decide))

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0 h1
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0 h1
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1
  exact block_876_900 n h876 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1) → (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3) → ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3

def H2 : Prop := ∀ n : ℕ, 900 < n → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1) → (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3) → ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1_H2_R1
