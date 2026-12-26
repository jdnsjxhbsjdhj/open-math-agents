import OMAReductions.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281659.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at core = 985 (cases in [836, 985]). -/

namespace OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

private theorem exists_836 (hp1 : Odd 836) (hp2 : Squarefree 836) (hp3 : (∀ first second : ℕ, 836 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 836) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_837 (hp1 : Odd 837) (hp2 : Squarefree 837) (hp3 : (∀ first second : ℕ, 837 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 837) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_838 (hp1 : Odd 838) (hp2 : Squarefree 838) (hp3 : (∀ first second : ℕ, 838 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 838) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_839 (hp1 : Odd 839) (hp2 : Squarefree 839) (hp3 : (∀ first second : ℕ, 839 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 839) x y z w :=
  by exact ⟨6, 42, 20, 34, ⟨306, by decide⟩, by decide⟩
private theorem exists_840 (hp1 : Odd 840) (hp2 : Squarefree 840) (hp3 : (∀ first second : ℕ, 840 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 840) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_841 (hp1 : Odd 841) (hp2 : Squarefree 841) (hp3 : (∀ first second : ℕ, 841 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 841) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 29 (by decide))
private theorem exists_842 (hp1 : Odd 842) (hp2 : Squarefree 842) (hp3 : (∀ first second : ℕ, 842 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 842) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_843 (hp1 : Odd 843) (hp2 : Squarefree 843) (hp3 : (∀ first second : ℕ, 843 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 843) x y z w :=
  by exact ⟨1, 31, 27, 41, ⟨337, by decide⟩, by decide⟩
private theorem exists_844 (hp1 : Odd 844) (hp2 : Squarefree 844) (hp3 : (∀ first second : ℕ, 844 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 844) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_845 (hp1 : Odd 845) (hp2 : Squarefree 845) (hp3 : (∀ first second : ℕ, 845 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 845) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 13 (by decide))
private theorem exists_846 (hp1 : Odd 846) (hp2 : Squarefree 846) (hp3 : (∀ first second : ℕ, 846 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 846) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_847 (hp1 : Odd 847) (hp2 : Squarefree 847) (hp3 : (∀ first second : ℕ, 847 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 847) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 11 (by decide))
private theorem exists_848 (hp1 : Odd 848) (hp2 : Squarefree 848) (hp3 : (∀ first second : ℕ, 848 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 848) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_849 (hp1 : Odd 849) (hp2 : Squarefree 849) (hp3 : (∀ first second : ℕ, 849 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 849) x y z w :=
  by exact ⟨0, 2, 56, 16, ⟨296, by decide⟩, by decide⟩
private theorem exists_850 (hp1 : Odd 850) (hp2 : Squarefree 850) (hp3 : (∀ first second : ℕ, 850 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 850) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_851 (hp1 : Odd 851) (hp2 : Squarefree 851) (hp3 : (∀ first second : ℕ, 851 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 851) x y z w :=
  by exact ⟨3, 41, 25, 33, ⟨307, by decide⟩, by decide⟩
private theorem exists_852 (hp1 : Odd 852) (hp2 : Squarefree 852) (hp3 : (∀ first second : ℕ, 852 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 852) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_853 (hp1 : Odd 853) (hp2 : Squarefree 853) (hp3 : (∀ first second : ℕ, 853 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 853) x y z w :=
  by exact ⟨1, 9, 9, 57, ⟨399, by decide⟩, by decide⟩
private theorem exists_854 (hp1 : Odd 854) (hp2 : Squarefree 854) (hp3 : (∀ first second : ℕ, 854 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 854) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_855 (hp1 : Odd 855) (hp2 : Squarefree 855) (hp3 : (∀ first second : ℕ, 855 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 855) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_856 (hp1 : Odd 856) (hp2 : Squarefree 856) (hp3 : (∀ first second : ℕ, 856 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 856) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_857 (hp1 : Odd 857) (hp2 : Squarefree 857) (hp3 : (∀ first second : ℕ, 857 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 857) x y z w :=
  by exact ⟨0, 42, 40, 8, ⟨264, by decide⟩, by decide⟩
private theorem exists_858 (hp1 : Odd 858) (hp2 : Squarefree 858) (hp3 : (∀ first second : ℕ, 858 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 858) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_859 (hp1 : Odd 859) (hp2 : Squarefree 859) (hp3 : (∀ first second : ℕ, 859 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 859) x y z w :=
  by exact ⟨2, 34, 26, 40, ⟨334, by decide⟩, by decide⟩
private theorem exists_860 (hp1 : Odd 860) (hp2 : Squarefree 860) (hp3 : (∀ first second : ℕ, 860 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 860) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_861 (hp1 : Odd 861) (hp2 : Squarefree 861) (hp3 : (∀ first second : ℕ, 861 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 861) x y z w :=
  by exact ⟨3, 47, 1, 35, ⟨307, by decide⟩, by decide⟩
private theorem exists_862 (hp1 : Odd 862) (hp2 : Squarefree 862) (hp3 : (∀ first second : ℕ, 862 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 862) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_863 (hp1 : Odd 863) (hp2 : Squarefree 863) (hp3 : (∀ first second : ℕ, 863 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 863) x y z w :=
  by exact ⟨6, 12, 46, 34, ⟨330, by decide⟩, by decide⟩
private theorem exists_864 (hp1 : Odd 864) (hp2 : Squarefree 864) (hp3 : (∀ first second : ℕ, 864 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 864) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_865 (hp1 : Odd 865) (hp2 : Squarefree 865) (hp3 : (∀ first second : ℕ, 865 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 865) x y z w :=
  by exact ⟨1, 5, 47, 35, ⟨335, by decide⟩, by decide⟩
private theorem exists_866 (hp1 : Odd 866) (hp2 : Squarefree 866) (hp3 : (∀ first second : ℕ, 866 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 866) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_867 (hp1 : Odd 867) (hp2 : Squarefree 867) (hp3 : (∀ first second : ℕ, 867 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 867) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 17 (by decide))
private theorem exists_868 (hp1 : Odd 868) (hp2 : Squarefree 868) (hp3 : (∀ first second : ℕ, 868 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 868) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_869 (hp1 : Odd 869) (hp2 : Squarefree 869) (hp3 : (∀ first second : ℕ, 869 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 869) x y z w :=
  by exact ⟨0, 24, 28, 46, ⟨360, by decide⟩, by decide⟩
private theorem exists_870 (hp1 : Odd 870) (hp2 : Squarefree 870) (hp3 : (∀ first second : ℕ, 870 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 870) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_871 (hp1 : Odd 871) (hp2 : Squarefree 871) (hp3 : (∀ first second : ℕ, 871 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 871) x y z w :=
  by exact ⟨5, 49, 23, 23, ⟨277, by decide⟩, by decide⟩
private theorem exists_872 (hp1 : Odd 872) (hp2 : Squarefree 872) (hp3 : (∀ first second : ℕ, 872 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 872) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_873 (hp1 : Odd 873) (hp2 : Squarefree 873) (hp3 : (∀ first second : ℕ, 873 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 873) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_874 (hp1 : Odd 874) (hp2 : Squarefree 874) (hp3 : (∀ first second : ℕ, 874 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 874) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_875 (hp1 : Odd 875) (hp2 : Squarefree 875) (hp3 : (∀ first second : ℕ, 875 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 875) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_876 (hp1 : Odd 876) (hp2 : Squarefree 876) (hp3 : (∀ first second : ℕ, 876 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 876) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_877 (hp1 : Odd 877) (hp2 : Squarefree 877) (hp3 : (∀ first second : ℕ, 877 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 877) x y z w :=
  by exact ⟨5, 13, 55, 17, ⟨299, by decide⟩, by decide⟩
private theorem exists_878 (hp1 : Odd 878) (hp2 : Squarefree 878) (hp3 : (∀ first second : ℕ, 878 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 878) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_879 (hp1 : Odd 879) (hp2 : Squarefree 879) (hp3 : (∀ first second : ℕ, 879 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 879) x y z w :=
  by exact ⟨1, 25, 39, 37, ⟨335, by decide⟩, by decide⟩
private theorem exists_880 (hp1 : Odd 880) (hp2 : Squarefree 880) (hp3 : (∀ first second : ℕ, 880 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 880) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_881 (hp1 : Odd 881) (hp2 : Squarefree 881) (hp3 : (∀ first second : ℕ, 881 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 881) x y z w :=
  by exact ⟨0, 14, 48, 32, ⟨328, by decide⟩, by decide⟩
private theorem exists_882 (hp1 : Odd 882) (hp2 : Squarefree 882) (hp3 : (∀ first second : ℕ, 882 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 882) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_883 (hp1 : Odd 883) (hp2 : Squarefree 883) (hp3 : (∀ first second : ℕ, 883 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 883) x y z w :=
  by exact ⟨1, 31, 13, 49, ⟨367, by decide⟩, by decide⟩
private theorem exists_884 (hp1 : Odd 884) (hp2 : Squarefree 884) (hp3 : (∀ first second : ℕ, 884 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 884) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_885 (hp1 : Odd 885) (hp2 : Squarefree 885) (hp3 : (∀ first second : ℕ, 885 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 885) x y z w :=
  by exact ⟨2, 24, 52, 16, ⟨294, by decide⟩, by decide⟩
private theorem exists_886 (hp1 : Odd 886) (hp2 : Squarefree 886) (hp3 : (∀ first second : ℕ, 886 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 886) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_887 (hp1 : Odd 887) (hp2 : Squarefree 887) (hp3 : (∀ first second : ℕ, 887 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 887) x y z w :=
  by exact ⟨1, 17, 3, 57, ⟨401, by decide⟩, by decide⟩
private theorem exists_888 (hp1 : Odd 888) (hp2 : Squarefree 888) (hp3 : (∀ first second : ℕ, 888 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 888) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_889 (hp1 : Odd 889) (hp2 : Squarefree 889) (hp3 : (∀ first second : ℕ, 889 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 889) x y z w :=
  by exact ⟨1, 25, 49, 23, ⟨305, by decide⟩, by decide⟩
private theorem exists_890 (hp1 : Odd 890) (hp2 : Squarefree 890) (hp3 : (∀ first second : ℕ, 890 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 890) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_891 (hp1 : Odd 891) (hp2 : Squarefree 891) (hp3 : (∀ first second : ℕ, 891 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 891) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_892 (hp1 : Odd 892) (hp2 : Squarefree 892) (hp3 : (∀ first second : ℕ, 892 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 892) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_893 (hp1 : Odd 893) (hp2 : Squarefree 893) (hp3 : (∀ first second : ℕ, 893 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 893) x y z w :=
  by exact ⟨0, 16, 20, 54, ⟨392, by decide⟩, by decide⟩
private theorem exists_894 (hp1 : Odd 894) (hp2 : Squarefree 894) (hp3 : (∀ first second : ℕ, 894 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 894) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_895 (hp1 : Odd 895) (hp2 : Squarefree 895) (hp3 : (∀ first second : ℕ, 895 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 895) x y z w :=
  by exact ⟨1, 23, 29, 47, ⟨367, by decide⟩, by decide⟩
private theorem exists_896 (hp1 : Odd 896) (hp2 : Squarefree 896) (hp3 : (∀ first second : ℕ, 896 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 896) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_897 (hp1 : Odd 897) (hp2 : Squarefree 897) (hp3 : (∀ first second : ℕ, 897 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 897) x y z w :=
  by exact ⟨3, 43, 41, 7, ⟨269, by decide⟩, by decide⟩
private theorem exists_898 (hp1 : Odd 898) (hp2 : Squarefree 898) (hp3 : (∀ first second : ℕ, 898 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 898) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_899 (hp1 : Odd 899) (hp2 : Squarefree 899) (hp3 : (∀ first second : ℕ, 899 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 899) x y z w :=
  by exact ⟨3, 49, 31, 15, ⟨269, by decide⟩, by decide⟩
private theorem exists_900 (hp1 : Odd 900) (hp2 : Squarefree 900) (hp3 : (∀ first second : ℕ, 900 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 900) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_901 (hp1 : Odd 901) (hp2 : Squarefree 901) (hp3 : (∀ first second : ℕ, 901 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 901) x y z w :=
  by exact ⟨2, 0, 60, 0, ⟨294, by decide⟩, by decide⟩
private theorem exists_902 (hp1 : Odd 902) (hp2 : Squarefree 902) (hp3 : (∀ first second : ℕ, 902 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 902) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_903 (hp1 : Odd 903) (hp2 : Squarefree 903) (hp3 : (∀ first second : ℕ, 903 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 903) x y z w :=
  by exact ⟨1, 21, 31, 47, ⟨369, by decide⟩, by decide⟩
private theorem exists_904 (hp1 : Odd 904) (hp2 : Squarefree 904) (hp3 : (∀ first second : ℕ, 904 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 904) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_905 (hp1 : Odd 905) (hp2 : Squarefree 905) (hp3 : (∀ first second : ℕ, 905 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 905) x y z w :=
  by exact ⟨24, 0, 40, 38, ⟨336, by decide⟩, by decide⟩
private theorem exists_906 (hp1 : Odd 906) (hp2 : Squarefree 906) (hp3 : (∀ first second : ℕ, 906 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 906) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_907 (hp1 : Odd 907) (hp2 : Squarefree 907) (hp3 : (∀ first second : ℕ, 907 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 907) x y z w :=
  by exact ⟨2, 2, 56, 22, ⟨314, by decide⟩, by decide⟩
private theorem exists_908 (hp1 : Odd 908) (hp2 : Squarefree 908) (hp3 : (∀ first second : ℕ, 908 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 908) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_909 (hp1 : Odd 909) (hp2 : Squarefree 909) (hp3 : (∀ first second : ℕ, 909 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 909) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_910 (hp1 : Odd 910) (hp2 : Squarefree 910) (hp3 : (∀ first second : ℕ, 910 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 910) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_911 (hp1 : Odd 911) (hp2 : Squarefree 911) (hp3 : (∀ first second : ℕ, 911 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 911) x y z w :=
  by exact ⟨3, 19, 5, 57, ⟨403, by decide⟩, by decide⟩
private theorem exists_912 (hp1 : Odd 912) (hp2 : Squarefree 912) (hp3 : (∀ first second : ℕ, 912 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 912) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_913 (hp1 : Odd 913) (hp2 : Squarefree 913) (hp3 : (∀ first second : ℕ, 913 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 913) x y z w :=
  by exact ⟨1, 43, 31, 29, ⟨305, by decide⟩, by decide⟩
private theorem exists_914 (hp1 : Odd 914) (hp2 : Squarefree 914) (hp3 : (∀ first second : ℕ, 914 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 914) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_915 (hp1 : Odd 915) (hp2 : Squarefree 915) (hp3 : (∀ first second : ℕ, 915 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 915) x y z w :=
  by exact ⟨1, 3, 59, 13, ⟨303, by decide⟩, by decide⟩
private theorem exists_916 (hp1 : Odd 916) (hp2 : Squarefree 916) (hp3 : (∀ first second : ℕ, 916 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 916) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_917 (hp1 : Odd 917) (hp2 : Squarefree 917) (hp3 : (∀ first second : ℕ, 917 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 917) x y z w :=
  by exact ⟨0, 8, 60, 2, ⟨296, by decide⟩, by decide⟩
private theorem exists_918 (hp1 : Odd 918) (hp2 : Squarefree 918) (hp3 : (∀ first second : ℕ, 918 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 918) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_919 (hp1 : Odd 919) (hp2 : Squarefree 919) (hp3 : (∀ first second : ℕ, 919 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 919) x y z w :=
  by exact ⟨5, 59, 13, 1, ⟨245, by decide⟩, by decide⟩
private theorem exists_920 (hp1 : Odd 920) (hp2 : Squarefree 920) (hp3 : (∀ first second : ℕ, 920 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 920) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_921 (hp1 : Odd 921) (hp2 : Squarefree 921) (hp3 : (∀ first second : ℕ, 921 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 921) x y z w :=
  by exact ⟨1, 17, 37, 45, ⟨367, by decide⟩, by decide⟩
private theorem exists_922 (hp1 : Odd 922) (hp2 : Squarefree 922) (hp3 : (∀ first second : ℕ, 922 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 922) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_923 (hp1 : Odd 923) (hp2 : Squarefree 923) (hp3 : (∀ first second : ℕ, 923 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 923) x y z w :=
  by exact ⟨2, 22, 48, 30, ⟨326, by decide⟩, by decide⟩
private theorem exists_924 (hp1 : Odd 924) (hp2 : Squarefree 924) (hp3 : (∀ first second : ℕ, 924 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 924) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_925 (hp1 : Odd 925) (hp2 : Squarefree 925) (hp3 : (∀ first second : ℕ, 925 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 925) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_926 (hp1 : Odd 926) (hp2 : Squarefree 926) (hp3 : (∀ first second : ℕ, 926 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 926) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_927 (hp1 : Odd 927) (hp2 : Squarefree 927) (hp3 : (∀ first second : ℕ, 927 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 927) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_928 (hp1 : Odd 928) (hp2 : Squarefree 928) (hp3 : (∀ first second : ℕ, 928 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 928) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_929 (hp1 : Odd 929) (hp2 : Squarefree 929) (hp3 : (∀ first second : ℕ, 929 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 929) x y z w :=
  by exact ⟨3, 1, 41, 45, ⟨371, by decide⟩, by decide⟩
private theorem exists_930 (hp1 : Odd 930) (hp2 : Squarefree 930) (hp3 : (∀ first second : ℕ, 930 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 930) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_931 (hp1 : Odd 931) (hp2 : Squarefree 931) (hp3 : (∀ first second : ℕ, 931 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 931) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_932 (hp1 : Odd 932) (hp2 : Squarefree 932) (hp3 : (∀ first second : ℕ, 932 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 932) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_933 (hp1 : Odd 933) (hp2 : Squarefree 933) (hp3 : (∀ first second : ℕ, 933 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 933) x y z w :=
  by exact ⟨1, 51, 13, 31, ⟨303, by decide⟩, by decide⟩
private theorem exists_934 (hp1 : Odd 934) (hp2 : Squarefree 934) (hp3 : (∀ first second : ℕ, 934 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 934) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_935 (hp1 : Odd 935) (hp2 : Squarefree 935) (hp3 : (∀ first second : ℕ, 935 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 935) x y z w :=
  by exact ⟨2, 44, 42, 6, ⟨274, by decide⟩, by decide⟩
private theorem exists_936 (hp1 : Odd 936) (hp2 : Squarefree 936) (hp3 : (∀ first second : ℕ, 936 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 936) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_937 (hp1 : Odd 937) (hp2 : Squarefree 937) (hp3 : (∀ first second : ℕ, 937 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 937) x y z w :=
  by exact ⟨0, 38, 48, 0, ⟨280, by decide⟩, by decide⟩
private theorem exists_938 (hp1 : Odd 938) (hp2 : Squarefree 938) (hp3 : (∀ first second : ℕ, 938 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 938) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_939 (hp1 : Odd 939) (hp2 : Squarefree 939) (hp3 : (∀ first second : ℕ, 939 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 939) x y z w :=
  by exact ⟨1, 21, 17, 55, ⟨399, by decide⟩, by decide⟩
private theorem exists_940 (hp1 : Odd 940) (hp2 : Squarefree 940) (hp3 : (∀ first second : ℕ, 940 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 940) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_941 (hp1 : Odd 941) (hp2 : Squarefree 941) (hp3 : (∀ first second : ℕ, 941 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 941) x y z w :=
  by exact ⟨0, 24, 52, 22, ⟨312, by decide⟩, by decide⟩
private theorem exists_942 (hp1 : Odd 942) (hp2 : Squarefree 942) (hp3 : (∀ first second : ℕ, 942 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 942) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_943 (hp1 : Odd 943) (hp2 : Squarefree 943) (hp3 : (∀ first second : ℕ, 943 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 943) x y z w :=
  by exact ⟨1, 1, 53, 31, ⟨337, by decide⟩, by decide⟩
private theorem exists_944 (hp1 : Odd 944) (hp2 : Squarefree 944) (hp3 : (∀ first second : ℕ, 944 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 944) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_945 (hp1 : Odd 945) (hp2 : Squarefree 945) (hp3 : (∀ first second : ℕ, 945 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 945) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_946 (hp1 : Odd 946) (hp2 : Squarefree 946) (hp3 : (∀ first second : ℕ, 946 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 946) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_947 (hp1 : Odd 947) (hp2 : Squarefree 947) (hp3 : (∀ first second : ℕ, 947 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 947) x y z w :=
  by exact ⟨2, 34, 18, 48, ⟨370, by decide⟩, by decide⟩
private theorem exists_948 (hp1 : Odd 948) (hp2 : Squarefree 948) (hp3 : (∀ first second : ℕ, 948 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 948) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_949 (hp1 : Odd 949) (hp2 : Squarefree 949) (hp3 : (∀ first second : ℕ, 949 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 949) x y z w :=
  by exact ⟨2, 16, 56, 20, ⟨314, by decide⟩, by decide⟩
private theorem exists_950 (hp1 : Odd 950) (hp2 : Squarefree 950) (hp3 : (∀ first second : ℕ, 950 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 950) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_951 (hp1 : Odd 951) (hp2 : Squarefree 951) (hp3 : (∀ first second : ℕ, 951 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 951) x y z w :=
  by exact ⟨2, 10, 42, 44, ⟨370, by decide⟩, by decide⟩
private theorem exists_952 (hp1 : Odd 952) (hp2 : Squarefree 952) (hp3 : (∀ first second : ℕ, 952 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 952) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_953 (hp1 : Odd 953) (hp2 : Squarefree 953) (hp3 : (∀ first second : ℕ, 953 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 953) x y z w :=
  by exact ⟨3, 21, 49, 31, ⟨333, by decide⟩, by decide⟩
private theorem exists_954 (hp1 : Odd 954) (hp2 : Squarefree 954) (hp3 : (∀ first second : ℕ, 954 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 954) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_955 (hp1 : Odd 955) (hp2 : Squarefree 955) (hp3 : (∀ first second : ℕ, 955 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 955) x y z w :=
  by exact ⟨2, 0, 30, 54, ⟨402, by decide⟩, by decide⟩
private theorem exists_956 (hp1 : Odd 956) (hp2 : Squarefree 956) (hp3 : (∀ first second : ℕ, 956 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 956) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_957 (hp1 : Odd 957) (hp2 : Squarefree 957) (hp3 : (∀ first second : ℕ, 957 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 957) x y z w :=
  by exact ⟨1, 9, 61, 5, ⟨303, by decide⟩, by decide⟩
private theorem exists_958 (hp1 : Odd 958) (hp2 : Squarefree 958) (hp3 : (∀ first second : ℕ, 958 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 958) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_959 (hp1 : Odd 959) (hp2 : Squarefree 959) (hp3 : (∀ first second : ℕ, 959 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 959) x y z w :=
  by exact ⟨6, 14, 52, 30, ⟨334, by decide⟩, by decide⟩
private theorem exists_960 (hp1 : Odd 960) (hp2 : Squarefree 960) (hp3 : (∀ first second : ℕ, 960 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 960) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_961 (hp1 : Odd 961) (hp2 : Squarefree 961) (hp3 : (∀ first second : ℕ, 961 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 961) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 31 (by decide))
private theorem exists_962 (hp1 : Odd 962) (hp2 : Squarefree 962) (hp3 : (∀ first second : ℕ, 962 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 962) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_963 (hp1 : Odd 963) (hp2 : Squarefree 963) (hp3 : (∀ first second : ℕ, 963 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 963) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_964 (hp1 : Odd 964) (hp2 : Squarefree 964) (hp3 : (∀ first second : ℕ, 964 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 964) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_965 (hp1 : Odd 965) (hp2 : Squarefree 965) (hp3 : (∀ first second : ℕ, 965 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 965) x y z w :=
  by exact ⟨0, 40, 44, 18, ⟨296, by decide⟩, by decide⟩
private theorem exists_966 (hp1 : Odd 966) (hp2 : Squarefree 966) (hp3 : (∀ first second : ℕ, 966 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 966) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_967 (hp1 : Odd 967) (hp2 : Squarefree 967) (hp3 : (∀ first second : ℕ, 967 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 967) x y z w :=
  by exact ⟨2, 4, 2, 62, ⟨430, by decide⟩, by decide⟩
private theorem exists_968 (hp1 : Odd 968) (hp2 : Squarefree 968) (hp3 : (∀ first second : ℕ, 968 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 968) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_969 (hp1 : Odd 969) (hp2 : Squarefree 969) (hp3 : (∀ first second : ℕ, 969 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 969) x y z w :=
  by exact ⟨1, 45, 35, 25, ⟨303, by decide⟩, by decide⟩
private theorem exists_970 (hp1 : Odd 970) (hp2 : Squarefree 970) (hp3 : (∀ first second : ℕ, 970 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 970) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_971 (hp1 : Odd 971) (hp2 : Squarefree 971) (hp3 : (∀ first second : ℕ, 971 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 971) x y z w :=
  by exact ⟨2, 8, 54, 30, ⟨338, by decide⟩, by decide⟩
private theorem exists_972 (hp1 : Odd 972) (hp2 : Squarefree 972) (hp3 : (∀ first second : ℕ, 972 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 972) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_973 (hp1 : Odd 973) (hp2 : Squarefree 973) (hp3 : (∀ first second : ℕ, 973 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 973) x y z w :=
  by exact ⟨1, 23, 49, 31, ⟨335, by decide⟩, by decide⟩
private theorem exists_974 (hp1 : Odd 974) (hp2 : Squarefree 974) (hp3 : (∀ first second : ℕ, 974 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 974) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_975 (hp1 : Odd 975) (hp2 : Squarefree 975) (hp3 : (∀ first second : ℕ, 975 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 975) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_976 (hp1 : Odd 976) (hp2 : Squarefree 976) (hp3 : (∀ first second : ℕ, 976 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 976) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_977 (hp1 : Odd 977) (hp2 : Squarefree 977) (hp3 : (∀ first second : ℕ, 977 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 977) x y z w :=
  by exact ⟨3, 27, 47, 31, ⟨333, by decide⟩, by decide⟩
private theorem exists_978 (hp1 : Odd 978) (hp2 : Squarefree 978) (hp3 : (∀ first second : ℕ, 978 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 978) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_979 (hp1 : Odd 979) (hp2 : Squarefree 979) (hp3 : (∀ first second : ℕ, 979 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 979) x y z w :=
  by exact ⟨5, 47, 1, 41, ⟨341, by decide⟩, by decide⟩
private theorem exists_980 (hp1 : Odd 980) (hp2 : Squarefree 980) (hp3 : (∀ first second : ℕ, 980 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 980) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_981 (hp1 : Odd 981) (hp2 : Squarefree 981) (hp3 : (∀ first second : ℕ, 981 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 981) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_982 (hp1 : Odd 982) (hp2 : Squarefree 982) (hp3 : (∀ first second : ℕ, 982 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 982) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_983 (hp1 : Odd 983) (hp2 : Squarefree 983) (hp3 : (∀ first second : ℕ, 983 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 983) x y z w :=
  by exact ⟨3, 45, 23, 37, ⟨333, by decide⟩, by decide⟩
private theorem exists_984 (hp1 : Odd 984) (hp2 : Squarefree 984) (hp3 : (∀ first second : ℕ, 984 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 984) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_985 (hp1 : Odd 985) (hp2 : Squarefree 985) (hp3 : (∀ first second : ℕ, 985 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 985) x y z w :=
  by exact ⟨2, 40, 20, 44, ⟨358, by decide⟩, by decide⟩

private theorem block_836_860 (core : ℕ) (hlo : 836 ≤ core) (hhi : core ≤ 860) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_836 h0 h1 h2
  · exact exists_837 h0 h1 h2
  · exact exists_838 h0 h1 h2
  · exact exists_839 h0 h1 h2
  · exact exists_840 h0 h1 h2
  · exact exists_841 h0 h1 h2
  · exact exists_842 h0 h1 h2
  · exact exists_843 h0 h1 h2
  · exact exists_844 h0 h1 h2
  · exact exists_845 h0 h1 h2
  · exact exists_846 h0 h1 h2
  · exact exists_847 h0 h1 h2
  · exact exists_848 h0 h1 h2
  · exact exists_849 h0 h1 h2
  · exact exists_850 h0 h1 h2
  · exact exists_851 h0 h1 h2
  · exact exists_852 h0 h1 h2
  · exact exists_853 h0 h1 h2
  · exact exists_854 h0 h1 h2
  · exact exists_855 h0 h1 h2
  · exact exists_856 h0 h1 h2
  · exact exists_857 h0 h1 h2
  · exact exists_858 h0 h1 h2
  · exact exists_859 h0 h1 h2
  · exact exists_860 h0 h1 h2
private theorem block_861_885 (core : ℕ) (hlo : 861 ≤ core) (hhi : core ≤ 885) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_861 h0 h1 h2
  · exact exists_862 h0 h1 h2
  · exact exists_863 h0 h1 h2
  · exact exists_864 h0 h1 h2
  · exact exists_865 h0 h1 h2
  · exact exists_866 h0 h1 h2
  · exact exists_867 h0 h1 h2
  · exact exists_868 h0 h1 h2
  · exact exists_869 h0 h1 h2
  · exact exists_870 h0 h1 h2
  · exact exists_871 h0 h1 h2
  · exact exists_872 h0 h1 h2
  · exact exists_873 h0 h1 h2
  · exact exists_874 h0 h1 h2
  · exact exists_875 h0 h1 h2
  · exact exists_876 h0 h1 h2
  · exact exists_877 h0 h1 h2
  · exact exists_878 h0 h1 h2
  · exact exists_879 h0 h1 h2
  · exact exists_880 h0 h1 h2
  · exact exists_881 h0 h1 h2
  · exact exists_882 h0 h1 h2
  · exact exists_883 h0 h1 h2
  · exact exists_884 h0 h1 h2
  · exact exists_885 h0 h1 h2
private theorem block_886_910 (core : ℕ) (hlo : 886 ≤ core) (hhi : core ≤ 910) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_886 h0 h1 h2
  · exact exists_887 h0 h1 h2
  · exact exists_888 h0 h1 h2
  · exact exists_889 h0 h1 h2
  · exact exists_890 h0 h1 h2
  · exact exists_891 h0 h1 h2
  · exact exists_892 h0 h1 h2
  · exact exists_893 h0 h1 h2
  · exact exists_894 h0 h1 h2
  · exact exists_895 h0 h1 h2
  · exact exists_896 h0 h1 h2
  · exact exists_897 h0 h1 h2
  · exact exists_898 h0 h1 h2
  · exact exists_899 h0 h1 h2
  · exact exists_900 h0 h1 h2
  · exact exists_901 h0 h1 h2
  · exact exists_902 h0 h1 h2
  · exact exists_903 h0 h1 h2
  · exact exists_904 h0 h1 h2
  · exact exists_905 h0 h1 h2
  · exact exists_906 h0 h1 h2
  · exact exists_907 h0 h1 h2
  · exact exists_908 h0 h1 h2
  · exact exists_909 h0 h1 h2
  · exact exists_910 h0 h1 h2
private theorem block_911_935 (core : ℕ) (hlo : 911 ≤ core) (hhi : core ≤ 935) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_911 h0 h1 h2
  · exact exists_912 h0 h1 h2
  · exact exists_913 h0 h1 h2
  · exact exists_914 h0 h1 h2
  · exact exists_915 h0 h1 h2
  · exact exists_916 h0 h1 h2
  · exact exists_917 h0 h1 h2
  · exact exists_918 h0 h1 h2
  · exact exists_919 h0 h1 h2
  · exact exists_920 h0 h1 h2
  · exact exists_921 h0 h1 h2
  · exact exists_922 h0 h1 h2
  · exact exists_923 h0 h1 h2
  · exact exists_924 h0 h1 h2
  · exact exists_925 h0 h1 h2
  · exact exists_926 h0 h1 h2
  · exact exists_927 h0 h1 h2
  · exact exists_928 h0 h1 h2
  · exact exists_929 h0 h1 h2
  · exact exists_930 h0 h1 h2
  · exact exists_931 h0 h1 h2
  · exact exists_932 h0 h1 h2
  · exact exists_933 h0 h1 h2
  · exact exists_934 h0 h1 h2
  · exact exists_935 h0 h1 h2
private theorem block_936_960 (core : ℕ) (hlo : 936 ≤ core) (hhi : core ≤ 960) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_936 h0 h1 h2
  · exact exists_937 h0 h1 h2
  · exact exists_938 h0 h1 h2
  · exact exists_939 h0 h1 h2
  · exact exists_940 h0 h1 h2
  · exact exists_941 h0 h1 h2
  · exact exists_942 h0 h1 h2
  · exact exists_943 h0 h1 h2
  · exact exists_944 h0 h1 h2
  · exact exists_945 h0 h1 h2
  · exact exists_946 h0 h1 h2
  · exact exists_947 h0 h1 h2
  · exact exists_948 h0 h1 h2
  · exact exists_949 h0 h1 h2
  · exact exists_950 h0 h1 h2
  · exact exists_951 h0 h1 h2
  · exact exists_952 h0 h1 h2
  · exact exists_953 h0 h1 h2
  · exact exists_954 h0 h1 h2
  · exact exists_955 h0 h1 h2
  · exact exists_956 h0 h1 h2
  · exact exists_957 h0 h1 h2
  · exact exists_958 h0 h1 h2
  · exact exists_959 h0 h1 h2
  · exact exists_960 h0 h1 h2
private theorem block_961_985 (core : ℕ) (hlo : 961 ≤ core) (hhi : core ≤ 985) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_961 h0 h1 h2
  · exact exists_962 h0 h1 h2
  · exact exists_963 h0 h1 h2
  · exact exists_964 h0 h1 h2
  · exact exists_965 h0 h1 h2
  · exact exists_966 h0 h1 h2
  · exact exists_967 h0 h1 h2
  · exact exists_968 h0 h1 h2
  · exact exists_969 h0 h1 h2
  · exact exists_970 h0 h1 h2
  · exact exists_971 h0 h1 h2
  · exact exists_972 h0 h1 h2
  · exact exists_973 h0 h1 h2
  · exact exists_974 h0 h1 h2
  · exact exists_975 h0 h1 h2
  · exact exists_976 h0 h1 h2
  · exact exists_977 h0 h1 h2
  · exact exists_978 h0 h1 h2
  · exact exists_979 h0 h1 h2
  · exact exists_980 h0 h1 h2
  · exact exists_981 h0 h1 h2
  · exact exists_982 h0 h1 h2
  · exact exists_983 h0 h1 h2
  · exact exists_984 h0 h1 h2
  · exact exists_985 h0 h1 h2

private theorem of_range (core : ℕ) (hlo : 836 ≤ core) (hN : core ≤ 985) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  rcases Nat.lt_or_ge core 861 with h861 | h861
  · exact block_836_860 core hlo (Nat.lt_succ_iff.mp h861) h0 h1 h2
  rcases Nat.lt_or_ge core 886 with h886 | h886
  · exact block_861_885 core h861 (Nat.lt_succ_iff.mp h886) h0 h1 h2
  rcases Nat.lt_or_ge core 911 with h911 | h911
  · exact block_886_910 core h886 (Nat.lt_succ_iff.mp h911) h0 h1 h2
  rcases Nat.lt_or_ge core 936 with h936 | h936
  · exact block_911_935 core h911 (Nat.lt_succ_iff.mp h936) h0 h1 h2
  rcases Nat.lt_or_ge core 961 with h961 | h961
  · exact block_936_960 core h936 (Nat.lt_succ_iff.mp h961) h0 h1 h2
  exact block_961_985 core h961 hN h0 h1 h2

def H1 : Prop := ∀ core : ℕ, 835 < core → core ≤ 985 → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

def H2 : Prop := ∀ core : ℕ, 985 < core → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

theorem H1_holds : H1 := by
  intro core hlo hhi h0 h1 h2
  have hl : 836 ≤ core := by omega
  exact of_range core hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 core hlo a0 a1 a2
  by_cases hle : core ≤ 985
  · exact h1 core hlo hle a0 a1 a2
  · exact h2 core (by omega) a0 a1 a2

end OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
