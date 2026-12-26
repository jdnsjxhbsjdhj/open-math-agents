import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275471.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at b = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 (hs : ¬ (∃ u v : ℕ, 751 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 751 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 751 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 49, 31, by decide⟩ hb
private theorem exists_752 (hs : ¬ (∃ u v : ℕ, 752 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 752 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 752 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 49, 33, by decide⟩ hb
private theorem exists_753 (hs : ¬ (∃ u v : ℕ, 753 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 753 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 753 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 53, 81, by decide⟩ hb
private theorem exists_754 (hs : ¬ (∃ u v : ℕ, 754 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 754 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 754 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 27, by decide⟩ hs
private theorem exists_755 (hs : ¬ (∃ u v : ℕ, 755 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 755 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 755 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 54, 15, by decide⟩ hb
private theorem exists_756 (hs : ¬ (∃ u v : ℕ, 756 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 756 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 756 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 54, 31, by decide⟩ hb
private theorem exists_757 (hs : ¬ (∃ u v : ℕ, 757 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 757 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 757 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 26, by decide⟩ hs
private theorem exists_758 (hs : ¬ (∃ u v : ℕ, 758 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 758 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 758 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 52, 15, by decide⟩ hb
private theorem exists_759 (hs : ¬ (∃ u v : ℕ, 759 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 759 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 759 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 53, 33, by decide⟩ hb
private theorem exists_760 (hs : ¬ (∃ u v : ℕ, 760 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 760 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 760 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 55, 17, by decide⟩ hb
private theorem exists_761 (hs : ¬ (∃ u v : ℕ, 761 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 761 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 761 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 20, by decide⟩ hs
private theorem exists_762 (hs : ¬ (∃ u v : ℕ, 762 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 762 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 762 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨38, 40, 15, by decide⟩ hb
private theorem exists_763 (hs : ¬ (∃ u v : ℕ, 763 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 763 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 763 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 55, 31, by decide⟩ hb
private theorem exists_764 (hs : ¬ (∃ u v : ℕ, 764 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 764 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 764 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 55, 17, by decide⟩ hb
private theorem exists_765 (hs : ¬ (∃ u v : ℕ, 765 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 765 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 765 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 27, by decide⟩ hs
private theorem exists_766 (hs : ¬ (∃ u v : ℕ, 766 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 766 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 766 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 54, 15, by decide⟩ hb
private theorem exists_767 (hs : ¬ (∃ u v : ℕ, 767 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 767 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 767 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 55, 31, by decide⟩ hb
private theorem exists_768 (hs : ¬ (∃ u v : ℕ, 768 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 768 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 768 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 55, 33, by decide⟩ hb
private theorem exists_769 (hs : ¬ (∃ u v : ℕ, 769 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 769 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 769 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 25, by decide⟩ hs
private theorem exists_770 (hs : ¬ (∃ u v : ℕ, 770 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 770 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 770 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 50, 15, by decide⟩ hb
private theorem exists_771 (hs : ¬ (∃ u v : ℕ, 771 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 771 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 771 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 48, 143, by decide⟩ hb
private theorem exists_772 (hs : ¬ (∃ u v : ℕ, 772 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 772 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 772 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 24, by decide⟩ hs
private theorem exists_773 (hs : ¬ (∃ u v : ℕ, 773 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 773 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 773 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 22, by decide⟩ hs
private theorem exists_774 (hs : ¬ (∃ u v : ℕ, 774 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 774 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 774 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 44, 15, by decide⟩ hb
private theorem exists_775 (hs : ¬ (∃ u v : ℕ, 775 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 775 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 775 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 55, 47, by decide⟩ hb
private theorem exists_776 (hs : ¬ (∃ u v : ℕ, 776 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 776 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 776 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 26, by decide⟩ hs
private theorem exists_777 (hs : ¬ (∃ u v : ℕ, 777 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 777 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 777 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 52, 15, by decide⟩ hb
private theorem exists_778 (hs : ¬ (∃ u v : ℕ, 778 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 778 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 778 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 27, by decide⟩ hs
private theorem exists_779 (hs : ¬ (∃ u v : ℕ, 779 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 779 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 779 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 54, 15, by decide⟩ hb
private theorem exists_780 (hs : ¬ (∃ u v : ℕ, 780 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 780 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 780 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨33, 45, 17, by decide⟩ hb
private theorem exists_781 (hs : ¬ (∃ u v : ℕ, 781 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 781 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 781 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 54, 79, by decide⟩ hb
private theorem exists_782 (hs : ¬ (∃ u v : ℕ, 782 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 782 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 782 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 41, 97, by decide⟩ hb
private theorem exists_783 (hs : ¬ (∃ u v : ℕ, 783 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 783 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 783 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 54, 49, by decide⟩ hb
private theorem exists_784 (hs : ¬ (∃ u v : ℕ, 784 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 784 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 784 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 28, by decide⟩ hs
private theorem exists_785 (hs : ¬ (∃ u v : ℕ, 785 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 785 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 785 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 28, by decide⟩ hs
private theorem exists_786 (hs : ¬ (∃ u v : ℕ, 786 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 786 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 786 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 56, 15, by decide⟩ hb
private theorem exists_787 (hs : ¬ (∃ u v : ℕ, 787 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 787 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 787 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨39, 40, 31, by decide⟩ hb
private theorem exists_788 (hs : ¬ (∃ u v : ℕ, 788 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 788 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 788 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 28, by decide⟩ hs
private theorem exists_789 (hs : ¬ (∃ u v : ℕ, 789 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 789 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 789 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 56, 15, by decide⟩ hb
private theorem exists_790 (hs : ¬ (∃ u v : ℕ, 790 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 790 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 790 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 53, 31, by decide⟩ hb
private theorem exists_791 (hs : ¬ (∃ u v : ℕ, 791 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 791 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 791 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 56, 31, by decide⟩ hb
private theorem exists_792 (hs : ¬ (∃ u v : ℕ, 792 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 792 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 792 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 54, 31, by decide⟩ hb
private theorem exists_793 (hs : ¬ (∃ u v : ℕ, 793 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 793 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 793 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 28, by decide⟩ hs
private theorem exists_794 (hs : ¬ (∃ u v : ℕ, 794 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 794 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 794 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 25, by decide⟩ hs
private theorem exists_795 (hs : ¬ (∃ u v : ℕ, 795 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 795 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 795 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 50, 15, by decide⟩ hb
private theorem exists_796 (hs : ¬ (∃ u v : ℕ, 796 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 796 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 796 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 54, 49, by decide⟩ hb
private theorem exists_797 (hs : ¬ (∃ u v : ℕ, 797 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 797 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 797 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 26, by decide⟩ hs
private theorem exists_798 (hs : ¬ (∃ u v : ℕ, 798 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 798 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 798 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 52, 15, by decide⟩ hb
private theorem exists_799 (hs : ¬ (∃ u v : ℕ, 799 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 799 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 799 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 55, 31, by decide⟩ hb
private theorem exists_800 (hs : ¬ (∃ u v : ℕ, 800 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 800 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 800 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 28, by decide⟩ hs
private theorem exists_801 (hs : ¬ (∃ u v : ℕ, 801 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 801 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 801 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 24, by decide⟩ hs
private theorem exists_802 (hs : ¬ (∃ u v : ℕ, 802 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 802 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 802 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 21, by decide⟩ hs
private theorem exists_803 (hs : ¬ (∃ u v : ℕ, 803 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 803 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 803 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨38, 42, 15, by decide⟩ hb
private theorem exists_804 (hs : ¬ (∃ u v : ℕ, 804 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 804 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 804 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 56, 33, by decide⟩ hb
private theorem exists_805 (hs : ¬ (∃ u v : ℕ, 805 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 805 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 805 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 52, 79, by decide⟩ hb
private theorem exists_806 (hs : ¬ (∃ u v : ℕ, 806 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 806 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 806 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨37, 43, 17, by decide⟩ hb
private theorem exists_807 (hs : ¬ (∃ u v : ℕ, 807 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 807 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 807 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 55, 81, by decide⟩ hb
private theorem exists_808 (hs : ¬ (∃ u v : ℕ, 808 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 808 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 808 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 22, by decide⟩ hs
private theorem exists_809 (hs : ¬ (∃ u v : ℕ, 809 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 809 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 809 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 28, by decide⟩ hs
private theorem exists_810 (hs : ¬ (∃ u v : ℕ, 810 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 810 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 810 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 27, by decide⟩ hs
private theorem exists_811 (hs : ¬ (∃ u v : ℕ, 811 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 811 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 811 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 54, 15, by decide⟩ hb
private theorem exists_812 (hs : ¬ (∃ u v : ℕ, 812 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 812 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 812 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨29, 49, 17, by decide⟩ hb
private theorem exists_813 (hs : ¬ (∃ u v : ℕ, 813 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 813 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 813 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 55, 33, by decide⟩ hb
private theorem exists_814 (hs : ¬ (∃ u v : ℕ, 814 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 814 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 814 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 57, 17, by decide⟩ hb
private theorem exists_815 (hs : ¬ (∃ u v : ℕ, 815 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 815 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 815 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 52, 31, by decide⟩ hb
private theorem exists_816 (hs : ¬ (∃ u v : ℕ, 816 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 816 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 816 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 57, 17, by decide⟩ hb
private theorem exists_817 (hs : ¬ (∃ u v : ℕ, 817 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 817 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 817 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨39, 41, 47, by decide⟩ hb
private theorem exists_818 (hs : ¬ (∃ u v : ℕ, 818 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 818 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 818 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 23, by decide⟩ hs
private theorem exists_819 (hs : ¬ (∃ u v : ℕ, 819 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 819 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 819 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 46, 15, by decide⟩ hb
private theorem exists_820 (hs : ¬ (∃ u v : ℕ, 820 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 820 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 820 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 28, by decide⟩ hs
private theorem exists_821 (hs : ¬ (∃ u v : ℕ, 821 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 821 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 821 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 25, by decide⟩ hs
private theorem exists_822 (hs : ¬ (∃ u v : ℕ, 822 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 822 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 822 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 50, 15, by decide⟩ hb
private theorem exists_823 (hs : ¬ (∃ u v : ℕ, 823 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 823 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 823 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 57, 31, by decide⟩ hb
private theorem exists_824 (hs : ¬ (∃ u v : ℕ, 824 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 824 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 824 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 57, 33, by decide⟩ hb
private theorem exists_825 (hs : ¬ (∃ u v : ℕ, 825 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 825 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 825 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 53, 81, by decide⟩ hb
private theorem exists_826 (hs : ¬ (∃ u v : ℕ, 826 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 826 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 826 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 57, 17, by decide⟩ hb
private theorem exists_827 (hs : ¬ (∃ u v : ℕ, 827 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 827 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 827 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 55, 31, by decide⟩ hb
private theorem exists_828 (hs : ¬ (∃ u v : ℕ, 828 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 828 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 828 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 57, 31, by decide⟩ hb
private theorem exists_829 (hs : ¬ (∃ u v : ℕ, 829 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 829 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 829 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 27, by decide⟩ hs
private theorem exists_830 (hs : ¬ (∃ u v : ℕ, 830 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 830 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 830 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 54, 15, by decide⟩ hb
private theorem exists_831 (hs : ¬ (∃ u v : ℕ, 831 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 831 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 831 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 53, 33, by decide⟩ hb
private theorem exists_832 (hs : ¬ (∃ u v : ℕ, 832 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 832 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 832 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 24, by decide⟩ hs
private theorem exists_833 (hs : ¬ (∃ u v : ℕ, 833 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 833 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 833 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 28, by decide⟩ hs
private theorem exists_834 (hs : ¬ (∃ u v : ℕ, 834 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 834 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 834 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 56, 15, by decide⟩ hb
private theorem exists_835 (hs : ¬ (∃ u v : ℕ, 835 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 835 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 835 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 57, 31, by decide⟩ hb
private theorem exists_836 (hs : ¬ (∃ u v : ℕ, 836 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 836 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 836 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 53, 17, by decide⟩ hb
private theorem exists_837 (hs : ¬ (∃ u v : ℕ, 837 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 837 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 837 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨36, 45, 31, by decide⟩ hb
private theorem exists_838 (hs : ¬ (∃ u v : ℕ, 838 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 838 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 838 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨36, 45, 33, by decide⟩ hb
private theorem exists_839 (hs : ¬ (∃ u v : ℕ, 839 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 839 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 839 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 52, 31, by decide⟩ hb
private theorem exists_840 (hs : ¬ (∃ u v : ℕ, 840 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 840 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 840 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 52, 33, by decide⟩ hb
private theorem exists_841 (hs : ¬ (∃ u v : ℕ, 841 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 841 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 841 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 29, by decide⟩ hs
private theorem exists_842 (hs : ¬ (∃ u v : ℕ, 842 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 842 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 842 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 29, by decide⟩ hs
private theorem exists_843 (hs : ¬ (∃ u v : ℕ, 843 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 843 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 843 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 58, 15, by decide⟩ hb
private theorem exists_844 (hs : ¬ (∃ u v : ℕ, 844 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 844 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 844 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 57, 17, by decide⟩ hb
private theorem exists_845 (hs : ¬ (∃ u v : ℕ, 845 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 845 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 845 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 29, by decide⟩ hs
private theorem exists_846 (hs : ¬ (∃ u v : ℕ, 846 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 846 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 846 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 58, 15, by decide⟩ hb
private theorem exists_847 (hs : ¬ (∃ u v : ℕ, 847 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 847 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 847 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 56, 31, by decide⟩ hb
private theorem exists_848 (hs : ¬ (∃ u v : ℕ, 848 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 848 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 848 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 28, by decide⟩ hs
private theorem exists_849 (hs : ¬ (∃ u v : ℕ, 849 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 849 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 849 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 56, 15, by decide⟩ hb
private theorem exists_850 (hs : ¬ (∃ u v : ℕ, 850 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 850 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 850 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 29, by decide⟩ hs
private theorem exists_851 (hs : ¬ (∃ u v : ℕ, 851 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 851 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 851 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 58, 15, by decide⟩ hb
private theorem exists_852 (hs : ¬ (∃ u v : ℕ, 852 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 852 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 852 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 55, 111, by decide⟩ hb
private theorem exists_853 (hs : ¬ (∃ u v : ℕ, 853 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 853 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 853 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 23, by decide⟩ hs
private theorem exists_854 (hs : ¬ (∃ u v : ℕ, 854 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 854 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 854 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨36, 46, 15, by decide⟩ hb
private theorem exists_855 (hs : ¬ (∃ u v : ℕ, 855 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 855 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 855 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 57, 31, by decide⟩ hb
private theorem exists_856 (hs : ¬ (∃ u v : ℕ, 856 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 856 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 856 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 57, 17, by decide⟩ hb
private theorem exists_857 (hs : ¬ (∃ u v : ℕ, 857 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 857 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 857 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 29, by decide⟩ hs
private theorem exists_858 (hs : ¬ (∃ u v : ℕ, 858 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 858 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 858 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 58, 15, by decide⟩ hb
private theorem exists_859 (hs : ¬ (∃ u v : ℕ, 859 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 859 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 859 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 57, 47, by decide⟩ hb
private theorem exists_860 (hs : ¬ (∃ u v : ℕ, 860 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 860 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 860 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 53, 17, by decide⟩ hb
private theorem exists_861 (hs : ¬ (∃ u v : ℕ, 861 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 861 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 861 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 58, 33, by decide⟩ hb
private theorem exists_862 (hs : ¬ (∃ u v : ℕ, 862 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 862 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 862 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨29, 51, 17, by decide⟩ hb
private theorem exists_863 (hs : ¬ (∃ u v : ℕ, 863 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 863 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 863 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 56, 31, by decide⟩ hb
private theorem exists_864 (hs : ¬ (∃ u v : ℕ, 864 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 864 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 864 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 56, 33, by decide⟩ hb
private theorem exists_865 (hs : ¬ (∃ u v : ℕ, 865 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 865 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 865 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 28, by decide⟩ hs
private theorem exists_866 (hs : ¬ (∃ u v : ℕ, 866 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 866 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 866 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 29, by decide⟩ hs
private theorem exists_867 (hs : ¬ (∃ u v : ℕ, 867 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 867 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 867 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 58, 15, by decide⟩ hb
private theorem exists_868 (hs : ¬ (∃ u v : ℕ, 868 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 868 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 868 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 55, 17, by decide⟩ hb
private theorem exists_869 (hs : ¬ (∃ u v : ℕ, 869 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 869 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 869 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨40, 43, 31, by decide⟩ hb
private theorem exists_870 (hs : ¬ (∃ u v : ℕ, 870 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 870 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 870 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 57, 17, by decide⟩ hb
private theorem exists_871 (hs : ¬ (∃ u v : ℕ, 871 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 871 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 871 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨39, 44, 31, by decide⟩ hb
private theorem exists_872 (hs : ¬ (∃ u v : ℕ, 872 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 872 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 872 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 26, by decide⟩ hs
private theorem exists_873 (hs : ¬ (∃ u v : ℕ, 873 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 873 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 873 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 27, by decide⟩ hs
private theorem exists_874 (hs : ¬ (∃ u v : ℕ, 874 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 874 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 874 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 54, 15, by decide⟩ hb
private theorem exists_875 (hs : ¬ (∃ u v : ℕ, 875 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 875 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 875 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨38, 45, 33, by decide⟩ hb
private theorem exists_876 (hs : ¬ (∃ u v : ℕ, 876 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 876 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 876 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 0, 335, by decide⟩ hb
private theorem exists_877 (hs : ¬ (∃ u v : ℕ, 877 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 877 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 877 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 29, by decide⟩ hs
private theorem exists_878 (hs : ¬ (∃ u v : ℕ, 878 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 878 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 878 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 58, 15, by decide⟩ hb
private theorem exists_879 (hs : ¬ (∃ u v : ℕ, 879 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 879 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 879 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 59, 33, by decide⟩ hb
private theorem exists_880 (hs : ¬ (∃ u v : ℕ, 880 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 880 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 880 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨32, 48, 79, by decide⟩ hb
private theorem exists_881 (hs : ¬ (∃ u v : ℕ, 881 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 881 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 881 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 25, by decide⟩ hs
private theorem exists_882 (hs : ¬ (∃ u v : ℕ, 882 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 882 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 882 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 21, by decide⟩ hs
private theorem exists_883 (hs : ¬ (∃ u v : ℕ, 883 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 883 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 883 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨42, 42, 15, by decide⟩ hb
private theorem exists_884 (hs : ¬ (∃ u v : ℕ, 884 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 884 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 884 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 28, by decide⟩ hs
private theorem exists_885 (hs : ¬ (∃ u v : ℕ, 885 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 885 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 885 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 56, 15, by decide⟩ hb
private theorem exists_886 (hs : ¬ (∃ u v : ℕ, 886 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 886 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 886 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 57, 17, by decide⟩ hb
private theorem exists_887 (hs : ¬ (∃ u v : ℕ, 887 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 887 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 887 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 59, 33, by decide⟩ hb
private theorem exists_888 (hs : ¬ (∃ u v : ℕ, 888 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 888 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 888 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨39, 45, 17, by decide⟩ hb
private theorem exists_889 (hs : ¬ (∃ u v : ℕ, 889 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 889 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 889 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 48, 31, by decide⟩ hb
private theorem exists_890 (hs : ¬ (∃ u v : ℕ, 890 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 890 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 890 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 29, by decide⟩ hs
private theorem exists_891 (hs : ¬ (∃ u v : ℕ, 891 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 891 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 891 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 58, 15, by decide⟩ hb
private theorem exists_892 (hs : ¬ (∃ u v : ℕ, 892 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 892 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 892 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 59, 17, by decide⟩ hb
private theorem exists_893 (hs : ¬ (∃ u v : ℕ, 893 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 893 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 893 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 59, 31, by decide⟩ hb
private theorem exists_894 (hs : ¬ (∃ u v : ℕ, 894 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 894 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 894 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 59, 33, by decide⟩ hb
private theorem exists_895 (hs : ¬ (∃ u v : ℕ, 895 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 895 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 895 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 58, 49, by decide⟩ hb
private theorem exists_896 (hs : ¬ (∃ u v : ℕ, 896 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 896 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 896 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨37, 47, 17, by decide⟩ hb
private theorem exists_897 (hs : ¬ (∃ u v : ℕ, 897 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 897 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 897 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 49, 33, by decide⟩ hb
private theorem exists_898 (hs : ¬ (∃ u v : ℕ, 898 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 898 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 898 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 27, by decide⟩ hs
private theorem exists_899 (hs : ¬ (∃ u v : ℕ, 899 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 899 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 899 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 54, 15, by decide⟩ hb
private theorem exists_900 (hs : ¬ (∃ u v : ℕ, 900 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 900 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 900 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 30, by decide⟩ hs

private theorem block_751_775 (b : ℕ) (hlo : 751 ≤ b) (hhi : b ≤ 775) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_776_800 (b : ℕ) (hlo : 776 ≤ b) (hhi : b ≤ 800) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_801_825 (b : ℕ) (hlo : 801 ≤ b) (hhi : b ≤ 825) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_826_850 (b : ℕ) (hlo : 826 ≤ b) (hhi : b ≤ 850) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_851_875 (b : ℕ) (hlo : 851 ≤ b) (hhi : b ≤ 875) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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
private theorem block_876_900 (b : ℕ) (hlo : 876 ≤ b) (hhi : b ≤ 900) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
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

private theorem of_range (b : ℕ) (hlo : 751 ≤ b) (hN : b ≤ 900) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  rcases Nat.lt_or_ge b 776 with h776 | h776
  · exact block_751_775 b hlo (Nat.lt_succ_iff.mp h776) h0 h1
  rcases Nat.lt_or_ge b 801 with h801 | h801
  · exact block_776_800 b h776 (Nat.lt_succ_iff.mp h801) h0 h1
  rcases Nat.lt_or_ge b 826 with h826 | h826
  · exact block_801_825 b h801 (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge b 851 with h851 | h851
  · exact block_826_850 b h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge b 876 with h876 | h876
  · exact block_851_875 b h851 (Nat.lt_succ_iff.mp h876) h0 h1
  exact block_876_900 b h876 hN h0 h1

def H1 : Prop := ∀ b : ℕ, 750 < b → b ≤ 900 → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

def H2 : Prop := ∀ b : ℕ, 900 < b → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

theorem H1_holds : H1 := by
  intro b hlo hhi h0 h1
  have hl : 751 ≤ b := by omega
  exact of_range b hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo a0 a1
  by_cases hle : b ≤ 900
  · exact h1 b hlo hle a0 a1
  · exact h2 b (by omega) a0 a1

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
