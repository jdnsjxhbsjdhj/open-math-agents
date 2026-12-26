import OMAReductions.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232463.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 751 ∧ q ≤ 751 ∧
      751 + Nat.primeCounting q = p + q :=
  ⟨719, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 47 = 15 by decide +kernel]⟩
private theorem exists_752 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 752 ∧ q ≤ 752 ∧
      752 + Nat.primeCounting q = p + q :=
  ⟨751, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_753 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 753 ∧ q ≤ 753 ∧
      753 + Nat.primeCounting q = p + q :=
  ⟨751, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_754 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 754 ∧ q ≤ 754 ∧
      754 + Nat.primeCounting q = p + q :=
  ⟨751, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_755 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 755 ∧ q ≤ 755 ∧
      755 + Nat.primeCounting q = p + q :=
  ⟨727, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_756 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 756 ∧ q ≤ 756 ∧
      756 + Nat.primeCounting q = p + q :=
  ⟨727, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_757 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 757 ∧ q ≤ 757 ∧
      757 + Nat.primeCounting q = p + q :=
  ⟨751, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_758 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 758 ∧ q ≤ 758 ∧
      758 + Nat.primeCounting q = p + q :=
  ⟨757, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_759 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 759 ∧ q ≤ 759 ∧
      759 + Nat.primeCounting q = p + q :=
  ⟨757, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_760 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 760 ∧ q ≤ 760 ∧
      760 + Nat.primeCounting q = p + q :=
  ⟨757, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_761 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 761 ∧ q ≤ 761 ∧
      761 + Nat.primeCounting q = p + q :=
  ⟨751, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_762 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 762 ∧ q ≤ 762 ∧
      762 + Nat.primeCounting q = p + q :=
  ⟨761, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_763 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 763 ∧ q ≤ 763 ∧
      763 + Nat.primeCounting q = p + q :=
  ⟨761, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_764 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 764 ∧ q ≤ 764 ∧
      764 + Nat.primeCounting q = p + q :=
  ⟨761, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_765 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 765 ∧ q ≤ 765 ∧
      765 + Nat.primeCounting q = p + q :=
  ⟨751, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_766 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 766 ∧ q ≤ 766 ∧
      766 + Nat.primeCounting q = p + q :=
  ⟨709, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 79 = 22 by decide +kernel]⟩
private theorem exists_767 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 767 ∧ q ≤ 767 ∧
      767 + Nat.primeCounting q = p + q :=
  ⟨761, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_768 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 768 ∧ q ≤ 768 ∧
      768 + Nat.primeCounting q = p + q :=
  ⟨761, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_769 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 769 ∧ q ≤ 769 ∧
      769 + Nat.primeCounting q = p + q :=
  ⟨727, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_770 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 770 ∧ q ≤ 770 ∧
      770 + Nat.primeCounting q = p + q :=
  ⟨769, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_771 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 771 ∧ q ≤ 771 ∧
      771 + Nat.primeCounting q = p + q :=
  ⟨769, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_772 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 772 ∧ q ≤ 772 ∧
      772 + Nat.primeCounting q = p + q :=
  ⟨769, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_773 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 773 ∧ q ≤ 773 ∧
      773 + Nat.primeCounting q = p + q :=
  ⟨701, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 97 = 25 by decide +kernel]⟩
private theorem exists_774 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 774 ∧ q ≤ 774 ∧
      774 + Nat.primeCounting q = p + q :=
  ⟨773, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_775 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 775 ∧ q ≤ 775 ∧
      775 + Nat.primeCounting q = p + q :=
  ⟨773, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_776 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 776 ∧ q ≤ 776 ∧
      776 + Nat.primeCounting q = p + q :=
  ⟨773, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_777 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 777 ∧ q ≤ 777 ∧
      777 + Nat.primeCounting q = p + q :=
  ⟨757, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_778 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 778 ∧ q ≤ 778 ∧
      778 + Nat.primeCounting q = p + q :=
  ⟨727, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_779 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 779 ∧ q ≤ 779 ∧
      779 + Nat.primeCounting q = p + q :=
  ⟨773, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_780 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 780 ∧ q ≤ 780 ∧
      780 + Nat.primeCounting q = p + q :=
  ⟨773, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_781 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 781 ∧ q ≤ 781 ∧
      781 + Nat.primeCounting q = p + q :=
  ⟨761, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_782 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 782 ∧ q ≤ 782 ∧
      782 + Nat.primeCounting q = p + q :=
  ⟨757, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 37 = 12 by decide +kernel]⟩
private theorem exists_783 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 783 ∧ q ≤ 783 ∧
      783 + Nat.primeCounting q = p + q :=
  ⟨773, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_784 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 784 ∧ q ≤ 784 ∧
      784 + Nat.primeCounting q = p + q :=
  ⟨773, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_785 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 785 ∧ q ≤ 785 ∧
      785 + Nat.primeCounting q = p + q :=
  ⟨757, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_786 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 786 ∧ q ≤ 786 ∧
      786 + Nat.primeCounting q = p + q :=
  ⟨761, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 37 = 12 by decide +kernel]⟩
private theorem exists_787 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 787 ∧ q ≤ 787 ∧
      787 + Nat.primeCounting q = p + q :=
  ⟨773, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_788 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 788 ∧ q ≤ 788 ∧
      788 + Nat.primeCounting q = p + q :=
  ⟨787, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_789 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 789 ∧ q ≤ 789 ∧
      789 + Nat.primeCounting q = p + q :=
  ⟨787, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_790 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 790 ∧ q ≤ 790 ∧
      790 + Nat.primeCounting q = p + q :=
  ⟨787, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_791 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 791 ∧ q ≤ 791 ∧
      791 + Nat.primeCounting q = p + q :=
  ⟨743, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 67 = 19 by decide +kernel]⟩
private theorem exists_792 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 792 ∧ q ≤ 792 ∧
      792 + Nat.primeCounting q = p + q :=
  ⟨773, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_793 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 793 ∧ q ≤ 793 ∧
      793 + Nat.primeCounting q = p + q :=
  ⟨787, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_794 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 794 ∧ q ≤ 794 ∧
      794 + Nat.primeCounting q = p + q :=
  ⟨787, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_795 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 795 ∧ q ≤ 795 ∧
      795 + Nat.primeCounting q = p + q :=
  ⟨743, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 73 = 21 by decide +kernel]⟩
private theorem exists_796 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 796 ∧ q ≤ 796 ∧
      796 + Nat.primeCounting q = p + q :=
  ⟨739, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 79 = 22 by decide +kernel]⟩
private theorem exists_797 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 797 ∧ q ≤ 797 ∧
      797 + Nat.primeCounting q = p + q :=
  ⟨787, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_798 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 798 ∧ q ≤ 798 ∧
      798 + Nat.primeCounting q = p + q :=
  ⟨797, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_799 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 799 ∧ q ≤ 799 ∧
      799 + Nat.primeCounting q = p + q :=
  ⟨797, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_800 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 800 ∧ q ≤ 800 ∧
      800 + Nat.primeCounting q = p + q :=
  ⟨797, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_801 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 801 ∧ q ≤ 801 ∧
      801 + Nat.primeCounting q = p + q :=
  ⟨787, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_802 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 802 ∧ q ≤ 802 ∧
      802 + Nat.primeCounting q = p + q :=
  ⟨773, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_803 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 803 ∧ q ≤ 803 ∧
      803 + Nat.primeCounting q = p + q :=
  ⟨797, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_804 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 804 ∧ q ≤ 804 ∧
      804 + Nat.primeCounting q = p + q :=
  ⟨797, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_805 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 805 ∧ q ≤ 805 ∧
      805 + Nat.primeCounting q = p + q :=
  ⟨773, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 47 = 15 by decide +kernel]⟩
private theorem exists_806 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 806 ∧ q ≤ 806 ∧
      806 + Nat.primeCounting q = p + q :=
  ⟨787, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_807 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 807 ∧ q ≤ 807 ∧
      807 + Nat.primeCounting q = p + q :=
  ⟨797, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_808 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 808 ∧ q ≤ 808 ∧
      808 + Nat.primeCounting q = p + q :=
  ⟨797, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_809 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 809 ∧ q ≤ 809 ∧
      809 + Nat.primeCounting q = p + q :=
  ⟨761, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 67 = 19 by decide +kernel]⟩
private theorem exists_810 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 810 ∧ q ≤ 810 ∧
      810 + Nat.primeCounting q = p + q :=
  ⟨809, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_811 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 811 ∧ q ≤ 811 ∧
      811 + Nat.primeCounting q = p + q :=
  ⟨809, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_812 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 812 ∧ q ≤ 812 ∧
      812 + Nat.primeCounting q = p + q :=
  ⟨811, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_813 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 813 ∧ q ≤ 813 ∧
      813 + Nat.primeCounting q = p + q :=
  ⟨811, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_814 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 814 ∧ q ≤ 814 ∧
      814 + Nat.primeCounting q = p + q :=
  ⟨811, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_815 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 815 ∧ q ≤ 815 ∧
      815 + Nat.primeCounting q = p + q :=
  ⟨809, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_816 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 816 ∧ q ≤ 816 ∧
      816 + Nat.primeCounting q = p + q :=
  ⟨809, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_817 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 817 ∧ q ≤ 817 ∧
      817 + Nat.primeCounting q = p + q :=
  ⟨811, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_818 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 818 ∧ q ≤ 818 ∧
      818 + Nat.primeCounting q = p + q :=
  ⟨811, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_819 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 819 ∧ q ≤ 819 ∧
      819 + Nat.primeCounting q = p + q :=
  ⟨809, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_820 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 820 ∧ q ≤ 820 ∧
      820 + Nat.primeCounting q = p + q :=
  ⟨809, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_821 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 821 ∧ q ≤ 821 ∧
      821 + Nat.primeCounting q = p + q :=
  ⟨811, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_822 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 822 ∧ q ≤ 822 ∧
      822 + Nat.primeCounting q = p + q :=
  ⟨821, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_823 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 823 ∧ q ≤ 823 ∧
      823 + Nat.primeCounting q = p + q :=
  ⟨821, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_824 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 824 ∧ q ≤ 824 ∧
      824 + Nat.primeCounting q = p + q :=
  ⟨823, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_825 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 825 ∧ q ≤ 825 ∧
      825 + Nat.primeCounting q = p + q :=
  ⟨823, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_826 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 826 ∧ q ≤ 826 ∧
      826 + Nat.primeCounting q = p + q :=
  ⟨823, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_827 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 827 ∧ q ≤ 827 ∧
      827 + Nat.primeCounting q = p + q :=
  ⟨821, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_828 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 828 ∧ q ≤ 828 ∧
      828 + Nat.primeCounting q = p + q :=
  ⟨827, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_829 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 829 ∧ q ≤ 829 ∧
      829 + Nat.primeCounting q = p + q :=
  ⟨827, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_830 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 830 ∧ q ≤ 830 ∧
      830 + Nat.primeCounting q = p + q :=
  ⟨829, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_831 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 831 ∧ q ≤ 831 ∧
      831 + Nat.primeCounting q = p + q :=
  ⟨829, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_832 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 832 ∧ q ≤ 832 ∧
      832 + Nat.primeCounting q = p + q :=
  ⟨829, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_833 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 833 ∧ q ≤ 833 ∧
      833 + Nat.primeCounting q = p + q :=
  ⟨827, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_834 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 834 ∧ q ≤ 834 ∧
      834 + Nat.primeCounting q = p + q :=
  ⟨827, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_835 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 835 ∧ q ≤ 835 ∧
      835 + Nat.primeCounting q = p + q :=
  ⟨829, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_836 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 836 ∧ q ≤ 836 ∧
      836 + Nat.primeCounting q = p + q :=
  ⟨829, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_837 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 837 ∧ q ≤ 837 ∧
      837 + Nat.primeCounting q = p + q :=
  ⟨827, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_838 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 838 ∧ q ≤ 838 ∧
      838 + Nat.primeCounting q = p + q :=
  ⟨827, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_839 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 839 ∧ q ≤ 839 ∧
      839 + Nat.primeCounting q = p + q :=
  ⟨829, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_840 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 840 ∧ q ≤ 840 ∧
      840 + Nat.primeCounting q = p + q :=
  ⟨839, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_841 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 841 ∧ q ≤ 841 ∧
      841 + Nat.primeCounting q = p + q :=
  ⟨839, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_842 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 842 ∧ q ≤ 842 ∧
      842 + Nat.primeCounting q = p + q :=
  ⟨839, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_843 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 843 ∧ q ≤ 843 ∧
      843 + Nat.primeCounting q = p + q :=
  ⟨829, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_844 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 844 ∧ q ≤ 844 ∧
      844 + Nat.primeCounting q = p + q :=
  ⟨787, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 79 = 22 by decide +kernel]⟩
private theorem exists_845 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 845 ∧ q ≤ 845 ∧
      845 + Nat.primeCounting q = p + q :=
  ⟨839, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_846 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 846 ∧ q ≤ 846 ∧
      846 + Nat.primeCounting q = p + q :=
  ⟨839, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_847 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 847 ∧ q ≤ 847 ∧
      847 + Nat.primeCounting q = p + q :=
  ⟨827, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_848 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 848 ∧ q ≤ 848 ∧
      848 + Nat.primeCounting q = p + q :=
  ⟨829, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_849 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 849 ∧ q ≤ 849 ∧
      849 + Nat.primeCounting q = p + q :=
  ⟨839, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_850 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 850 ∧ q ≤ 850 ∧
      850 + Nat.primeCounting q = p + q :=
  ⟨839, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_851 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 851 ∧ q ≤ 851 ∧
      851 + Nat.primeCounting q = p + q :=
  ⟨823, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_852 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 852 ∧ q ≤ 852 ∧
      852 + Nat.primeCounting q = p + q :=
  ⟨827, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 37 = 12 by decide +kernel]⟩
private theorem exists_853 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 853 ∧ q ≤ 853 ∧
      853 + Nat.primeCounting q = p + q :=
  ⟨839, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_854 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 854 ∧ q ≤ 854 ∧
      854 + Nat.primeCounting q = p + q :=
  ⟨853, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_855 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 855 ∧ q ≤ 855 ∧
      855 + Nat.primeCounting q = p + q :=
  ⟨853, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_856 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 856 ∧ q ≤ 856 ∧
      856 + Nat.primeCounting q = p + q :=
  ⟨853, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_857 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 857 ∧ q ≤ 857 ∧
      857 + Nat.primeCounting q = p + q :=
  ⟨829, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_858 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 858 ∧ q ≤ 858 ∧
      858 + Nat.primeCounting q = p + q :=
  ⟨857, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_859 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 859 ∧ q ≤ 859 ∧
      859 + Nat.primeCounting q = p + q :=
  ⟨857, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_860 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 860 ∧ q ≤ 860 ∧
      860 + Nat.primeCounting q = p + q :=
  ⟨859, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_861 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 861 ∧ q ≤ 861 ∧
      861 + Nat.primeCounting q = p + q :=
  ⟨859, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_862 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 862 ∧ q ≤ 862 ∧
      862 + Nat.primeCounting q = p + q :=
  ⟨859, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_863 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 863 ∧ q ≤ 863 ∧
      863 + Nat.primeCounting q = p + q :=
  ⟨857, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_864 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 864 ∧ q ≤ 864 ∧
      864 + Nat.primeCounting q = p + q :=
  ⟨863, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_865 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 865 ∧ q ≤ 865 ∧
      865 + Nat.primeCounting q = p + q :=
  ⟨863, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_866 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 866 ∧ q ≤ 866 ∧
      866 + Nat.primeCounting q = p + q :=
  ⟨863, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_867 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 867 ∧ q ≤ 867 ∧
      867 + Nat.primeCounting q = p + q :=
  ⟨857, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_868 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 868 ∧ q ≤ 868 ∧
      868 + Nat.primeCounting q = p + q :=
  ⟨857, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_869 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 869 ∧ q ≤ 869 ∧
      869 + Nat.primeCounting q = p + q :=
  ⟨863, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_870 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 870 ∧ q ≤ 870 ∧
      870 + Nat.primeCounting q = p + q :=
  ⟨863, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_871 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 871 ∧ q ≤ 871 ∧
      871 + Nat.primeCounting q = p + q :=
  ⟨857, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_872 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 872 ∧ q ≤ 872 ∧
      872 + Nat.primeCounting q = p + q :=
  ⟨853, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_873 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 873 ∧ q ≤ 873 ∧
      873 + Nat.primeCounting q = p + q :=
  ⟨863, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_874 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 874 ∧ q ≤ 874 ∧
      874 + Nat.primeCounting q = p + q :=
  ⟨863, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_875 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 875 ∧ q ≤ 875 ∧
      875 + Nat.primeCounting q = p + q :=
  ⟨827, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 67 = 19 by decide +kernel]⟩
private theorem exists_876 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 876 ∧ q ≤ 876 ∧
      876 + Nat.primeCounting q = p + q :=
  ⟨857, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_877 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 877 ∧ q ≤ 877 ∧
      877 + Nat.primeCounting q = p + q :=
  ⟨863, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_878 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 878 ∧ q ≤ 878 ∧
      878 + Nat.primeCounting q = p + q :=
  ⟨877, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_879 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 879 ∧ q ≤ 879 ∧
      879 + Nat.primeCounting q = p + q :=
  ⟨877, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_880 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 880 ∧ q ≤ 880 ∧
      880 + Nat.primeCounting q = p + q :=
  ⟨877, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_881 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 881 ∧ q ≤ 881 ∧
      881 + Nat.primeCounting q = p + q :=
  ⟨853, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_882 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 882 ∧ q ≤ 882 ∧
      882 + Nat.primeCounting q = p + q :=
  ⟨881, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_883 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 883 ∧ q ≤ 883 ∧
      883 + Nat.primeCounting q = p + q :=
  ⟨881, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_884 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 884 ∧ q ≤ 884 ∧
      884 + Nat.primeCounting q = p + q :=
  ⟨883, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_885 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 885 ∧ q ≤ 885 ∧
      885 + Nat.primeCounting q = p + q :=
  ⟨883, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_886 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 886 ∧ q ≤ 886 ∧
      886 + Nat.primeCounting q = p + q :=
  ⟨883, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_887 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 887 ∧ q ≤ 887 ∧
      887 + Nat.primeCounting q = p + q :=
  ⟨881, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_888 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 888 ∧ q ≤ 888 ∧
      888 + Nat.primeCounting q = p + q :=
  ⟨887, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_889 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 889 ∧ q ≤ 889 ∧
      889 + Nat.primeCounting q = p + q :=
  ⟨887, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_890 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 890 ∧ q ≤ 890 ∧
      890 + Nat.primeCounting q = p + q :=
  ⟨887, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_891 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 891 ∧ q ≤ 891 ∧
      891 + Nat.primeCounting q = p + q :=
  ⟨881, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_892 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 892 ∧ q ≤ 892 ∧
      892 + Nat.primeCounting q = p + q :=
  ⟨881, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_893 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 893 ∧ q ≤ 893 ∧
      893 + Nat.primeCounting q = p + q :=
  ⟨887, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_894 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 894 ∧ q ≤ 894 ∧
      894 + Nat.primeCounting q = p + q :=
  ⟨887, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_895 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 895 ∧ q ≤ 895 ∧
      895 + Nat.primeCounting q = p + q :=
  ⟨881, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_896 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 896 ∧ q ≤ 896 ∧
      896 + Nat.primeCounting q = p + q :=
  ⟨877, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_897 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 897 ∧ q ≤ 897 ∧
      897 + Nat.primeCounting q = p + q :=
  ⟨887, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_898 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 898 ∧ q ≤ 898 ∧
      898 + Nat.primeCounting q = p + q :=
  ⟨887, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_899 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 899 ∧ q ≤ 899 ∧
      899 + Nat.primeCounting q = p + q :=
  ⟨857, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_900 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 900 ∧ q ≤ 900 ∧
      900 + Nat.primeCounting q = p + q :=
  ⟨881, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

def H2 : Prop := ∀ n : ℕ, 900 < n → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1
