import OMAReductions.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343897.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1000 (cases in [851, 1000]). -/

namespace OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_851 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 851 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 294, 543, by decide, by decide, by decide, by decide, ⟨696213, by decide⟩⟩
private theorem exists_852 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 852 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 156, 672, by decide, by decide, by decide, by decide, ⟨459072, by decide⟩⟩
private theorem exists_853 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 853 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨26, 268, 533, by decide, by decide, by decide, by decide, ⟨627718, by decide⟩⟩
private theorem exists_854 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 854 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 56, 784, by decide, by decide, by decide, by decide, ⟨193648, by decide⟩⟩
private theorem exists_855 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 855 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 441, 360, by decide, by decide, by decide, by decide, ⟨695628, by decide⟩⟩
private theorem exists_856 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 856 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 824, 16, by decide, by decide, by decide, by decide, ⟨63232, by decide⟩⟩
private theorem exists_857 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 857 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 3, 840, by decide, by decide, by decide, by decide, ⟨33516, by decide⟩⟩
private theorem exists_858 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 858 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 426, 426, by decide, by decide, by decide, by decide, ⟨791082, by decide⟩⟩
private theorem exists_859 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 859 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 151, 704, by decide, by decide, by decide, by decide, ⟨463432, by decide⟩⟩
private theorem exists_860 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 860 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 42, 800, by decide, by decide, by decide, by decide, ⟨151512, by decide⟩⟩
private theorem exists_861 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 861 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 5, 850, by decide, by decide, by decide, by decide, ⟨23060, by decide⟩⟩
private theorem exists_862 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 862 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 782, 12, by decide, by decide, by decide, by decide, ⟨113968, by decide⟩⟩
private theorem exists_863 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 863 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨23, 794, 23, by decide, by decide, by decide, by decide, ⟨108077, by decide⟩⟩
private theorem exists_864 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 864 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 48, 768, by decide, by decide, by decide, by decide, ⟨188928, by decide⟩⟩
private theorem exists_865 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 865 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 5, 840, by decide, by decide, by decide, by decide, ⟨48800, by decide⟩⟩
private theorem exists_866 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 866 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 214, 632, by decide, by decide, by decide, by decide, ⟨590576, by decide⟩⟩
private theorem exists_867 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 867 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 177, 660, by decide, by decide, by decide, by decide, ⟨512100, by decide⟩⟩
private theorem exists_868 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 868 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 350, 490, by decide, by decide, by decide, by decide, ⟨748720, by decide⟩⟩
private theorem exists_869 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 869 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨45, 615, 164, by decide, by decide, by decide, by decide, ⟨455100, by decide⟩⟩
private theorem exists_870 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 870 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 10, 850, by decide, by decide, by decide, by decide, ⟨43550, by decide⟩⟩
private theorem exists_871 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 871 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 460, 387, by decide, by decide, by decide, by decide, ⟨776688, by decide⟩⟩
private theorem exists_872 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 872 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 14, 832, by decide, by decide, by decide, by decide, ⟨77272, by decide⟩⟩
private theorem exists_873 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 873 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 18, 837, by decide, by decide, by decide, by decide, ⟨77193, by decide⟩⟩
private theorem exists_874 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 874 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨50, 430, 344, by decide, by decide, by decide, by decide, ⟨657040, by decide⟩⟩
private theorem exists_875 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 875 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 28, 819, by decide, by decide, by decide, by decide, ⟨117502, by decide⟩⟩
private theorem exists_876 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 876 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 52, 816, by decide, by decide, by decide, by decide, ⟨185792, by decide⟩⟩
private theorem exists_877 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 877 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨30, 700, 117, by decide, by decide, by decide, by decide, ⟨367230, by decide⟩⟩
private theorem exists_878 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 878 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 32, 814, by decide, by decide, by decide, by decide, ⟨133472, by decide⟩⟩
private theorem exists_879 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 879 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 483, 384, by decide, by decide, by decide, by decide, ⟨808632, by decide⟩⟩
private theorem exists_880 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 880 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 160, 688, by decide, by decide, by decide, by decide, ⟨483584, by decide⟩⟩
private theorem exists_881 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 881 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 22, 847, by decide, by decide, by decide, by decide, ⟨85712, by decide⟩⟩
private theorem exists_882 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 882 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨28, 728, 98, by decide, by decide, by decide, by decide, ⟨321832, by decide⟩⟩
private theorem exists_883 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 883 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 239, 616, by decide, by decide, by decide, by decide, ⟨643552, by decide⟩⟩
private theorem exists_884 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 884 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 429, 429, by decide, by decide, by decide, by decide, ⟨803088, by decide⟩⟩
private theorem exists_885 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 885 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 15, 840, by decide, by decide, by decide, by decide, ⟨87300, by decide⟩⟩
private theorem exists_886 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 886 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨44, 308, 490, by decide, by decide, by decide, by decide, ⟨670208, by decide⟩⟩
private theorem exists_887 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 887 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 100, 775, by decide, by decide, by decide, by decide, ⟨338750, by decide⟩⟩
private theorem exists_888 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 888 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 856, 24, by decide, by decide, by decide, by decide, ⟨90592, by decide⟩⟩
private theorem exists_889 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 889 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨33, 11, 812, by decide, by decide, by decide, by decide, ⟨149468, by decide⟩⟩
private theorem exists_890 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 890 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 70, 816, by decide, by decide, by decide, by decide, ⟨249136, by decide⟩⟩
private theorem exists_891 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 891 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 49, 812, by decide, by decide, by decide, by decide, ⟨185444, by decide⟩⟩
private theorem exists_892 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 892 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨26, 312, 528, by decide, by decide, by decide, by decide, ⟨722592, by decide⟩⟩
private theorem exists_893 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 893 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 166, 721, by decide, by decide, by decide, by decide, ⟨521833, by decide⟩⟩
private theorem exists_894 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 894 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 38, 836, by decide, by decide, by decide, by decide, ⟨145616, by decide⟩⟩
private theorem exists_895 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 895 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 700, 187, by decide, by decide, by decide, by decide, ⟨570704, by decide⟩⟩
private theorem exists_896 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 896 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 624, 240, by decide, by decide, by decide, by decide, ⟨654336, by decide⟩⟩
private theorem exists_897 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 897 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 63, 828, by decide, by decide, by decide, by decide, ⟨227772, by decide⟩⟩
private theorem exists_898 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 898 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 130, 750, by decide, by decide, by decide, by decide, ⟨426570, by decide⟩⟩
private theorem exists_899 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 899 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 315, 576, by decide, by decide, by decide, by decide, ⟨790992, by decide⟩⟩
private theorem exists_900 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 900 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 445, 445, by decide, by decide, by decide, by decide, ⟨863300, by decide⟩⟩
private theorem exists_901 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 901 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 173, 686, by decide, by decide, by decide, by decide, ⟨523292, by decide⟩⟩
private theorem exists_902 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 902 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 280, 614, by decide, by decide, by decide, by decide, ⟨749512, by decide⟩⟩
private theorem exists_903 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 903 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 593, 308, by decide, by decide, by decide, by decide, ⟨796132, by decide⟩⟩
private theorem exists_904 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 904 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 166, 736, by decide, by decide, by decide, by decide, ⟨532568, by decide⟩⟩
private theorem exists_905 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 905 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨55, 583, 212, by decide, by decide, by decide, by decide, ⟨557348, by decide⟩⟩
private theorem exists_906 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 906 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 650, 230, by decide, by decide, by decide, by decide, ⟨652730, by decide⟩⟩
private theorem exists_907 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 907 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 2, 903, by decide, by decide, by decide, by decide, ⟨9253, by decide⟩⟩
private theorem exists_908 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 908 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 784, 96, by decide, by decide, by decide, by decide, ⟨331072, by decide⟩⟩
private theorem exists_909 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 909 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 81, 810, by decide, by decide, by decide, by decide, ⟨288684, by decide⟩⟩
private theorem exists_910 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 910 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 52, 832, by decide, by decide, by decide, by decide, ⟨197392, by decide⟩⟩
private theorem exists_911 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 911 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 29, 812, by decide, by decide, by decide, by decide, ⟨184324, by decide⟩⟩
private theorem exists_912 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 912 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨36, 636, 204, by decide, by decide, by decide, by decide, ⟨574272, by decide⟩⟩
private theorem exists_913 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 913 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 70, 837, by decide, by decide, by decide, by decide, ⟨255747, by decide⟩⟩
private theorem exists_914 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 914 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 22, 858, by decide, by decide, by decide, by decide, ⟨113762, by decide⟩⟩
private theorem exists_915 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 915 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 225, 636, by decide, by decide, by decide, by decide, ⟨631044, by decide⟩⟩
private theorem exists_916 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 916 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨28, 700, 160, by decide, by decide, by decide, by decide, ⟨495040, by decide⟩⟩
private theorem exists_917 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 917 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 91, 796, by decide, by decide, by decide, by decide, ⟨322268, by decide⟩⟩
private theorem exists_918 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 918 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 28, 882, by decide, by decide, by decide, by decide, ⟨109312, by decide⟩⟩
private theorem exists_919 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 919 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 65, 840, by decide, by decide, by decide, by decide, ⟨240100, by decide⟩⟩
private theorem exists_920 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 920 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨45, 179, 651, by decide, by decide, by decide, by decide, ⟨532848, by decide⟩⟩
private theorem exists_921 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 921 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 478, 425, by decide, by decide, by decide, by decide, ⟨885917, by decide⟩⟩
private theorem exists_922 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 922 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 182, 728, by decide, by decide, by decide, by decide, ⟨578032, by decide⟩⟩
private theorem exists_923 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 923 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 169, 728, by decide, by decide, by decide, by decide, ⟨538772, by decide⟩⟩
private theorem exists_924 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 924 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 236, 684, by decide, by decide, by decide, by decide, ⟨703672, by decide⟩⟩
private theorem exists_925 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 925 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 313, 610, by decide, by decide, by decide, by decide, ⟨832252, by decide⟩⟩
private theorem exists_926 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 926 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 280, 622, by decide, by decide, by decide, by decide, ⟨760328, by decide⟩⟩
private theorem exists_927 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 927 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨30, 578, 289, by decide, by decide, by decide, by decide, ⟨732904, by decide⟩⟩
private theorem exists_928 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 928 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨32, 736, 128, by decide, by decide, by decide, by decide, ⟨421888, by decide⟩⟩
private theorem exists_929 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 929 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 371, 540, by decide, by decide, by decide, by decide, ⟨873756, by decide⟩⟩
private theorem exists_930 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 930 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 770, 138, by decide, by decide, by decide, by decide, ⟨464486, by decide⟩⟩
private theorem exists_931 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 931 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 117, 760, by decide, by decide, by decide, by decide, ⟨403236, by decide⟩⟩
private theorem exists_932 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 932 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 588, 308, by decide, by decide, by decide, by decide, ⟨791112, by decide⟩⟩
private theorem exists_933 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 933 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨31, 521, 350, by decide, by decide, by decide, by decide, ⟨799604, by decide⟩⟩
private theorem exists_934 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 934 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 21, 891, by decide, by decide, by decide, by decide, ⟨97152, by decide⟩⟩
private theorem exists_935 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 935 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 413, 508, by decide, by decide, by decide, by decide, ⟨914788, by decide⟩⟩
private theorem exists_936 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 936 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 200, 720, by decide, by decide, by decide, by decide, ⟨628480, by decide⟩⟩
private theorem exists_937 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 937 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 598, 321, by decide, by decide, by decide, by decide, ⟨837147, by decide⟩⟩
private theorem exists_938 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 938 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 681, 239, by decide, by decide, by decide, by decide, ⟨709968, by decide⟩⟩
private theorem exists_939 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 939 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 845, 68, by decide, by decide, by decide, by decide, ⟨254332, by decide⟩⟩
private theorem exists_940 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 940 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 636, 256, by decide, by decide, by decide, by decide, ⟨713088, by decide⟩⟩
private theorem exists_941 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 941 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 25, 904, by decide, by decide, by decide, by decide, ⟨102752, by decide⟩⟩
private theorem exists_942 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 942 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 60, 840, by decide, by decide, by decide, by decide, ⟨239400, by decide⟩⟩
private theorem exists_943 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 943 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 147, 742, by decide, by decide, by decide, by decide, ⟨487788, by decide⟩⟩
private theorem exists_944 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 944 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 416, 512, by decide, by decide, by decide, by decide, ⟨928768, by decide⟩⟩
private theorem exists_945 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 945 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 55, 880, by decide, by decide, by decide, by decide, ⟨212300, by decide⟩⟩
private theorem exists_946 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 946 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 910, 10, by decide, by decide, by decide, by decide, ⟨61750, by decide⟩⟩
private theorem exists_947 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 947 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 749, 184, by decide, by decide, by decide, by decide, ⟨601132, by decide⟩⟩
private theorem exists_948 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 948 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 828, 108, by decide, by decide, by decide, by decide, ⟨390312, by decide⟩⟩
private theorem exists_949 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 949 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 735, 196, by decide, by decide, by decide, by decide, ⟨628572, by decide⟩⟩
private theorem exists_950 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 950 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 60, 882, by decide, by decide, by decide, by decide, ⟨231456, by decide⟩⟩
private theorem exists_951 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 951 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 882, 33, by decide, by decide, by decide, by decide, ⟨141912, by decide⟩⟩
private theorem exists_952 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 952 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 462, 462, by decide, by decide, by decide, by decide, ⟨931392, by decide⟩⟩
private theorem exists_953 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 953 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 819, 108, by decide, by decide, by decide, by decide, ⟨387972, by decide⟩⟩
private theorem exists_954 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 954 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 440, 506, by decide, by decide, by decide, by decide, ⟨970552, by decide⟩⟩
private theorem exists_955 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 955 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 897, 40, by decide, by decide, by decide, by decide, ⟨159708, by decide⟩⟩
private theorem exists_956 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 956 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 724, 208, by decide, by decide, by decide, by decide, ⟨657472, by decide⟩⟩
private theorem exists_957 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 957 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 213, 720, by decide, by decide, by decide, by decide, ⟨670176, by decide⟩⟩
private theorem exists_958 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 958 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 12, 910, by decide, by decide, by decide, by decide, ⟨100236, by decide⟩⟩
private theorem exists_959 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 959 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 525, 420, by decide, by decide, by decide, by decide, ⟨961380, by decide⟩⟩
private theorem exists_960 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 960 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 892, 60, by decide, by decide, by decide, by decide, ⟨233728, by decide⟩⟩
private theorem exists_961 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 961 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 895, 44, by decide, by decide, by decide, by decide, ⟨176132, by decide⟩⟩
private theorem exists_962 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 962 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 14, 938, by decide, by decide, by decide, by decide, ⟨62566, by decide⟩⟩
private theorem exists_963 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 963 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 927, 18, by decide, by decide, by decide, by decide, ⟨80028, by decide⟩⟩
private theorem exists_964 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 964 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 44, 880, by decide, by decide, by decide, by decide, ⟨193600, by decide⟩⟩
private theorem exists_965 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 965 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 191, 764, by decide, by decide, by decide, by decide, ⟨636412, by decide⟩⟩
private theorem exists_966 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 966 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 482, 482, by decide, by decide, by decide, by decide, ⟨1012682, by decide⟩⟩
private theorem exists_967 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 967 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 800, 135, by decide, by decide, by decide, by decide, ⟨473680, by decide⟩⟩
private theorem exists_968 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 968 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 325, 633, by decide, by decide, by decide, by decide, ⟨896920, by decide⟩⟩
private theorem exists_969 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 969 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 575, 360, by decide, by decide, by decide, by decide, ⟨903740, by decide⟩⟩
private theorem exists_970 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 970 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 20, 930, by decide, by decide, by decide, by decide, ⟨95300, by decide⟩⟩
private theorem exists_971 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 971 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 82, 861, by decide, by decide, by decide, by decide, ⟨314552, by decide⟩⟩
private theorem exists_972 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 972 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 428, 524, by decide, by decide, by decide, by decide, ⟨978136, by decide⟩⟩
private theorem exists_973 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 973 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 49, 910, by decide, by decide, by decide, by decide, ⟨197372, by decide⟩⟩
private theorem exists_974 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 974 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 47, 893, by decide, by decide, by decide, by decide, ⟨200408, by decide⟩⟩
private theorem exists_975 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 975 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 515, 450, by decide, by decide, by decide, by decide, ⟨1010300, by decide⟩⟩
private theorem exists_976 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 976 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 64, 896, by decide, by decide, by decide, by decide, ⟨252928, by decide⟩⟩
private theorem exists_977 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 977 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 953, 16, by decide, by decide, by decide, by decide, ⟨68192, by decide⟩⟩
private theorem exists_978 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 978 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 196, 754, by decide, by decide, by decide, by decide, ⟨646772, by decide⟩⟩
private theorem exists_979 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 979 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 33, 924, by decide, by decide, by decide, by decide, ⟨143748, by decide⟩⟩
private theorem exists_980 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 980 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 819, 135, by decide, by decide, by decide, by decide, ⟨483912, by decide⟩⟩
private theorem exists_981 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 981 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 35, 924, by decide, by decide, by decide, by decide, ⟨151228, by decide⟩⟩
private theorem exists_982 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 982 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 882, 72, by decide, by decide, by decide, by decide, ⟨281232, by decide⟩⟩
private theorem exists_983 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 983 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 802, 171, by decide, by decide, by decide, by decide, ⟨598021, by decide⟩⟩
private theorem exists_984 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 984 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 463, 491, by decide, by decide, by decide, by decide, ⟨992104, by decide⟩⟩
private theorem exists_985 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 985 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨45, 295, 600, by decide, by decide, by decide, by decide, ⟨786900, by decide⟩⟩
private theorem exists_986 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 986 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 756, 216, by decide, by decide, by decide, by decide, ⟨712152, by decide⟩⟩
private theorem exists_987 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 987 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 749, 224, by decide, by decide, by decide, by decide, ⟨731668, by decide⟩⟩
private theorem exists_988 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 988 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 850, 70, by decide, by decide, by decide, by decide, ⟨284240, by decide⟩⟩
private theorem exists_989 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 989 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 956, 25, by decide, by decide, by decide, by decide, ⟨105296, by decide⟩⟩
private theorem exists_990 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 990 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 840, 126, by decide, by decide, by decide, by decide, ⟨463176, by decide⟩⟩
private theorem exists_991 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 991 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 624, 351, by decide, by decide, by decide, by decide, ⟨955032, by decide⟩⟩
private theorem exists_992 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 992 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 400, 560, by decide, by decide, by decide, by decide, ⟨977920, by decide⟩⟩
private theorem exists_993 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 993 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 7, 952, by decide, by decide, by decide, by decide, ⟨91868, by decide⟩⟩
private theorem exists_994 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 994 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 590, 400, by decide, by decide, by decide, by decide, ⟨1028720, by decide⟩⟩
private theorem exists_995 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 995 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 188, 799, by decide, by decide, by decide, by decide, ⟨654992, by decide⟩⟩
private theorem exists_996 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 996 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 4, 988, by decide, by decide, by decide, by decide, ⟨20248, by decide⟩⟩
private theorem exists_997 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 997 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 260, 725, by decide, by decide, by decide, by decide, ⟨822010, by decide⟩⟩
private theorem exists_998 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 998 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 2, 990, by decide, by decide, by decide, by decide, ⟨18174, by decide⟩⟩
private theorem exists_999 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 999 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 781, 196, by decide, by decide, by decide, by decide, ⟨668228, by decide⟩⟩
private theorem exists_1000 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1000 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 32, 936, by decide, by decide, by decide, by decide, ⟨153472, by decide⟩⟩

private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000

private theorem of_range (n : ℕ) (hlo : 851 ≤ n) (hN : n ≤ 1000) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n hlo (Nat.lt_succ_iff.mp h876)
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901)
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926)
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951)
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976)
  exact block_976_1000 n h976 hN

def H1 : Prop := ∀ n : ℕ, 850 < n → n ≤ 1000 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 851 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
