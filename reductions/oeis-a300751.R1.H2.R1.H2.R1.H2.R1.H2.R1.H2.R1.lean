import OMAReductions.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a300751.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1000 (cases in [851, 1000]). -/

namespace OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_851 (_hpos : 0 < 851) :
    ∃ x y z w : ℕ, 851 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 3, 29, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_852 (_hpos : 0 < 852) :
    ∃ x y z w : ℕ, 852 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 1, 15, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_853 (_hpos : 0 < 853) :
    ∃ x y z w : ℕ, 853 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 0, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_854 (_hpos : 0 < 854) :
    ∃ x y z w : ℕ, 854 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 25, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_855 (_hpos : 0 < 855) :
    ∃ x y z w : ℕ, 855 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 1, 29, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_856 (_hpos : 0 < 856) :
    ∃ x y z w : ℕ, 856 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 8, 2, 28, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_857 (_hpos : 0 < 857) :
    ∃ x y z w : ℕ, 857 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 18, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_858 (_hpos : 0 < 858) :
    ∃ x y z w : ℕ, 858 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 25, 14, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_859 (_hpos : 0 < 859) :
    ∃ x y z w : ℕ, 859 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 27, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_860 (_hpos : 0 < 860) :
    ∃ x y z w : ℕ, 860 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 15, 25, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_861 (_hpos : 0 < 861) :
    ∃ x y z w : ℕ, 861 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 26, 4, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_862 (_hpos : 0 < 862) :
    ∃ x y z w : ℕ, 862 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 3, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_863 (_hpos : 0 < 863) :
    ∃ x y z w : ℕ, 863 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 9, 7, 27, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_864 (_hpos : 0 < 864) :
    ∃ x y z w : ℕ, 864 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 8, 20, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_865 (_hpos : 0 < 865) :
    ∃ x y z w : ℕ, 865 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 15, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_866 (_hpos : 0 < 866) :
    ∃ x y z w : ℕ, 866 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 29, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_867 (_hpos : 0 < 867) :
    ∃ x y z w : ℕ, 867 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 28, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_868 (_hpos : 0 < 868) :
    ∃ x y z w : ℕ, 868 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 20, 16, 14, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨4, by decide⟩)⟩
private theorem exists_869 (_hpos : 0 < 869) :
    ∃ x y z w : ℕ, 869 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 26, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_870 (_hpos : 0 < 870) :
    ∃ x y z w : ℕ, 870 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 29, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_871 (_hpos : 0 < 871) :
    ∃ x y z w : ℕ, 871 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 2, 1, 29, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_872 (_hpos : 0 < 872) :
    ∃ x y z w : ℕ, 872 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 24, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_873 (_hpos : 0 < 873) :
    ∃ x y z w : ℕ, 873 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 28, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_874 (_hpos : 0 < 874) :
    ∃ x y z w : ℕ, 874 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 17, 21, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_875 (_hpos : 0 < 875) :
    ∃ x y z w : ℕ, 875 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 23, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_876 (_hpos : 0 < 876) :
    ∃ x y z w : ℕ, 876 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 9, 13, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_877 (_hpos : 0 < 877) :
    ∃ x y z w : ℕ, 877 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 1, 26, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_878 (_hpos : 0 < 878) :
    ∃ x y z w : ℕ, 878 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 5, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_879 (_hpos : 0 < 879) :
    ∃ x y z w : ℕ, 879 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 5, 29, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_880 (_hpos : 0 < 880) :
    ∃ x y z w : ℕ, 880 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨12, 4, 24, 12, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_881 (_hpos : 0 < 881) :
    ∃ x y z w : ℕ, 881 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 29, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_882 (_hpos : 0 < 882) :
    ∃ x y z w : ℕ, 882 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 12, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_883 (_hpos : 0 < 883) :
    ∃ x y z w : ℕ, 883 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 4, 29, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_884 (_hpos : 0 < 884) :
    ∃ x y z w : ℕ, 884 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 22, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_885 (_hpos : 0 < 885) :
    ∃ x y z w : ℕ, 885 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 14, 20, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_886 (_hpos : 0 < 886) :
    ∃ x y z w : ℕ, 886 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 28, 10, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_887 (_hpos : 0 < 887) :
    ∃ x y z w : ℕ, 887 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 25, 15, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_888 (_hpos : 0 < 888) :
    ∃ x y z w : ℕ, 888 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 2, 26, 12, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_889 (_hpos : 0 < 889) :
    ∃ x y z w : ℕ, 889 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 6, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_890 (_hpos : 0 < 890) :
    ∃ x y z w : ℕ, 890 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 24, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_891 (_hpos : 0 < 891) :
    ∃ x y z w : ℕ, 891 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 7, 29, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_892 (_hpos : 0 < 892) :
    ∃ x y z w : ℕ, 892 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 26, 14, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_893 (_hpos : 0 < 893) :
    ∃ x y z w : ℕ, 893 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 3, 20, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_894 (_hpos : 0 < 894) :
    ∃ x y z w : ℕ, 894 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 19, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_895 (_hpos : 0 < 895) :
    ∃ x y z w : ℕ, 895 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 23, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_896 (_hpos : 0 < 896) :
    ∃ x y z w : ℕ, 896 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 16, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_897 (_hpos : 0 < 897) :
    ∃ x y z w : ℕ, 897 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 16, 24, 8, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_898 (_hpos : 0 < 898) :
    ∃ x y z w : ℕ, 898 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 15, 12, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_899 (_hpos : 0 < 899) :
    ∃ x y z w : ℕ, 899 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 29, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_900 (_hpos : 0 < 900) :
    ∃ x y z w : ℕ, 900 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 23, 19, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_901 (_hpos : 0 < 901) :
    ∃ x y z w : ℕ, 901 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 26, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_902 (_hpos : 0 < 902) :
    ∃ x y z w : ℕ, 902 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 27, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_903 (_hpos : 0 < 903) :
    ∃ x y z w : ℕ, 903 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 30, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_904 (_hpos : 0 < 904) :
    ∃ x y z w : ℕ, 904 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 24, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_905 (_hpos : 0 < 905) :
    ∃ x y z w : ℕ, 905 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 26, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_906 (_hpos : 0 < 906) :
    ∃ x y z w : ℕ, 906 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 1, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_907 (_hpos : 0 < 907) :
    ∃ x y z w : ℕ, 907 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 13, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_908 (_hpos : 0 < 908) :
    ∃ x y z w : ℕ, 908 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 30, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_909 (_hpos : 0 < 909) :
    ∃ x y z w : ℕ, 909 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 30, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_910 (_hpos : 0 < 910) :
    ∃ x y z w : ℕ, 910 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 3, 30, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_911 (_hpos : 0 < 911) :
    ∃ x y z w : ℕ, 911 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 15, 26, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_912 (_hpos : 0 < 912) :
    ∃ x y z w : ℕ, 912 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 28, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_913 (_hpos : 0 < 913) :
    ∃ x y z w : ℕ, 913 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 30, 2, 3, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_914 (_hpos : 0 < 914) :
    ∃ x y z w : ℕ, 914 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 29, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_915 (_hpos : 0 < 915) :
    ∃ x y z w : ℕ, 915 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 17, 9, 23, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_916 (_hpos : 0 < 916) :
    ∃ x y z w : ℕ, 916 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 1, 17, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_917 (_hpos : 0 < 917) :
    ∃ x y z w : ℕ, 917 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 17, 22, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_918 (_hpos : 0 < 918) :
    ∃ x y z w : ℕ, 918 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 25, 16, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_919 (_hpos : 0 < 919) :
    ∃ x y z w : ℕ, 919 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 11, 13, 25, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_920 (_hpos : 0 < 920) :
    ∃ x y z w : ℕ, 920 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 30, 2, 4, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_921 (_hpos : 0 < 921) :
    ∃ x y z w : ℕ, 921 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 4, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_922 (_hpos : 0 < 922) :
    ∃ x y z w : ℕ, 922 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 27, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_923 (_hpos : 0 < 923) :
    ∃ x y z w : ℕ, 923 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 5, 27, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_924 (_hpos : 0 < 924) :
    ∃ x y z w : ℕ, 924 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 29, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_925 (_hpos : 0 < 925) :
    ∃ x y z w : ℕ, 925 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 30, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_926 (_hpos : 0 < 926) :
    ∃ x y z w : ℕ, 926 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 26, 9, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_927 (_hpos : 0 < 927) :
    ∃ x y z w : ℕ, 927 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 30, 1, 1, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_928 (_hpos : 0 < 928) :
    ∃ x y z w : ℕ, 928 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 28, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_929 (_hpos : 0 < 929) :
    ∃ x y z w : ℕ, 929 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 23, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_930 (_hpos : 0 < 930) :
    ∃ x y z w : ℕ, 930 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 29, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_931 (_hpos : 0 < 931) :
    ∃ x y z w : ℕ, 931 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 25, 13, 11, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_932 (_hpos : 0 < 932) :
    ∃ x y z w : ℕ, 932 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 12, 2, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_933 (_hpos : 0 < 933) :
    ∃ x y z w : ℕ, 933 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 20, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_934 (_hpos : 0 < 934) :
    ∃ x y z w : ℕ, 934 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 14, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_935 (_hpos : 0 < 935) :
    ∃ x y z w : ℕ, 935 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 23, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_936 (_hpos : 0 < 936) :
    ∃ x y z w : ℕ, 936 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 16, 10, 24, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_937 (_hpos : 0 < 937) :
    ∃ x y z w : ℕ, 937 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 18, 17, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_938 (_hpos : 0 < 938) :
    ∃ x y z w : ℕ, 938 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 20, 3, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_939 (_hpos : 0 < 939) :
    ∃ x y z w : ℕ, 939 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 25, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_940 (_hpos : 0 < 940) :
    ∃ x y z w : ℕ, 940 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 30, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_941 (_hpos : 0 < 941) :
    ∃ x y z w : ℕ, 941 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 6, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_942 (_hpos : 0 < 942) :
    ∃ x y z w : ℕ, 942 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 4, 30, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_943 (_hpos : 0 < 943) :
    ∃ x y z w : ℕ, 943 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 29, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_944 (_hpos : 0 < 944) :
    ∃ x y z w : ℕ, 944 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 12, 4, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_945 (_hpos : 0 < 945) :
    ∃ x y z w : ℕ, 945 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 26, 10, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_946 (_hpos : 0 < 946) :
    ∃ x y z w : ℕ, 946 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 20, 4, 23, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_947 (_hpos : 0 < 947) :
    ∃ x y z w : ℕ, 947 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨9, 4, 3, 29, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_948 (_hpos : 0 < 948) :
    ∃ x y z w : ℕ, 948 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 8, 22, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_949 (_hpos : 0 < 949) :
    ∃ x y z w : ℕ, 949 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 19, 22, 10, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_950 (_hpos : 0 < 950) :
    ∃ x y z w : ℕ, 950 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 25, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_951 (_hpos : 0 < 951) :
    ∃ x y z w : ℕ, 951 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 25, 17, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_952 (_hpos : 0 < 952) :
    ∃ x y z w : ℕ, 952 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 26, 16, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_953 (_hpos : 0 < 953) :
    ∃ x y z w : ℕ, 953 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 25, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_954 (_hpos : 0 < 954) :
    ∃ x y z w : ℕ, 954 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 7, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_955 (_hpos : 0 < 955) :
    ∃ x y z w : ℕ, 955 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 28, 13, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_956 (_hpos : 0 < 956) :
    ∃ x y z w : ℕ, 956 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨18, 12, 2, 22, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨6, by decide⟩⟩
private theorem exists_957 (_hpos : 0 < 957) :
    ∃ x y z w : ℕ, 957 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 28, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_958 (_hpos : 0 < 958) :
    ∃ x y z w : ℕ, 958 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 27, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_959 (_hpos : 0 < 959) :
    ∃ x y z w : ℕ, 959 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 9, 29, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_960 (_hpos : 0 < 960) :
    ∃ x y z w : ℕ, 960 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨20, 20, 4, 12, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_961 (_hpos : 0 < 961) :
    ∃ x y z w : ℕ, 961 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 10, 29, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_962 (_hpos : 0 < 962) :
    ∃ x y z w : ℕ, 962 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 17, 23, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_963 (_hpos : 0 < 963) :
    ∃ x y z w : ℕ, 963 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 15, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_964 (_hpos : 0 < 964) :
    ∃ x y z w : ℕ, 964 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 18, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_965 (_hpos : 0 < 965) :
    ∃ x y z w : ℕ, 965 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 20, 6, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_966 (_hpos : 0 < 966) :
    ∃ x y z w : ℕ, 966 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 26, 11, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_967 (_hpos : 0 < 967) :
    ∃ x y z w : ℕ, 967 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 29, 11, 1, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_968 (_hpos : 0 < 968) :
    ∃ x y z w : ℕ, 968 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 30, 2, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_969 (_hpos : 0 < 969) :
    ∃ x y z w : ℕ, 969 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 31, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_970 (_hpos : 0 < 970) :
    ∃ x y z w : ℕ, 970 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 31, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_971 (_hpos : 0 < 971) :
    ∃ x y z w : ℕ, 971 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 29, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_972 (_hpos : 0 < 972) :
    ∃ x y z w : ℕ, 972 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 26, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_973 (_hpos : 0 < 973) :
    ∃ x y z w : ℕ, 973 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 30, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_974 (_hpos : 0 < 974) :
    ∃ x y z w : ℕ, 974 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 21, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_975 (_hpos : 0 < 975) :
    ∃ x y z w : ℕ, 975 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 1, 31, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_976 (_hpos : 0 < 976) :
    ∃ x y z w : ℕ, 976 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 24, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_977 (_hpos : 0 < 977) :
    ∃ x y z w : ℕ, 977 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 28, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_978 (_hpos : 0 < 978) :
    ∃ x y z w : ℕ, 978 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 23, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_979 (_hpos : 0 < 979) :
    ∃ x y z w : ℕ, 979 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 15, 15, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_980 (_hpos : 0 < 980) :
    ∃ x y z w : ℕ, 980 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 23, 21, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_981 (_hpos : 0 < 981) :
    ∃ x y z w : ℕ, 981 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 22, 22, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_982 (_hpos : 0 < 982) :
    ∃ x y z w : ℕ, 982 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 28, 14, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_983 (_hpos : 0 < 983) :
    ∃ x y z w : ℕ, 983 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 30, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_984 (_hpos : 0 < 984) :
    ∃ x y z w : ℕ, 984 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨18, 14, 8, 20, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨6, by decide⟩⟩
private theorem exists_985 (_hpos : 0 < 985) :
    ∃ x y z w : ℕ, 985 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 29, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_986 (_hpos : 0 < 986) :
    ∃ x y z w : ℕ, 986 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 31, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_987 (_hpos : 0 < 987) :
    ∃ x y z w : ℕ, 987 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 12, 29, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_988 (_hpos : 0 < 988) :
    ∃ x y z w : ℕ, 988 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 1, 19, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_989 (_hpos : 0 < 989) :
    ∃ x y z w : ℕ, 989 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 30, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_990 (_hpos : 0 < 990) :
    ∃ x y z w : ℕ, 990 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 31, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_991 (_hpos : 0 < 991) :
    ∃ x y z w : ℕ, 991 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 25, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_992 (_hpos : 0 < 992) :
    ∃ x y z w : ℕ, 992 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 12, 8, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_993 (_hpos : 0 < 993) :
    ∃ x y z w : ℕ, 993 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 8, 23, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_994 (_hpos : 0 < 994) :
    ∃ x y z w : ℕ, 994 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 16, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_995 (_hpos : 0 < 995) :
    ∃ x y z w : ℕ, 995 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 16, 3, 27, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_996 (_hpos : 0 < 996) :
    ∃ x y z w : ℕ, 996 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 9, 17, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_997 (_hpos : 0 < 997) :
    ∃ x y z w : ℕ, 997 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 12, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_998 (_hpos : 0 < 998) :
    ∃ x y z w : ℕ, 998 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 9, 1, 30, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_999 (_hpos : 0 < 999) :
    ∃ x y z w : ℕ, 999 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 5, 31, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1000 (_hpos : 0 < 1000) :
    ∃ x y z w : ℕ, 1000 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 4, 28, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩

private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0

private theorem of_range (n : ℕ) (hlo : 851 ≤ n) (hN : n ≤ 1000) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n hlo (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  exact block_976_1000 n h976 hN h0

def H1 : Prop := ∀ n : ℕ, 850 < n → n ≤ 1000 → 0 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop := ∀ n : ℕ, 1000 < n → 0 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 851 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1000
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
