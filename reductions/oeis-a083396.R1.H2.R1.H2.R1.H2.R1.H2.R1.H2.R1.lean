import OMAReductions.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083396.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 751) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_752 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 752) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_753 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 753) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_754 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 754) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_755 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 755) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_756 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 756) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_757 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 757) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_758 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 758) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_759 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 759) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_760 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 760) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_761 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 761) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_762 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 762) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_763 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 763) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_764 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 764) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_765 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 765) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_766 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 766) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_767 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 767) :=
  ⟨583, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_768 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 768) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_769 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 769) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_770 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 770) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_771 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 771) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_772 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 772) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_773 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 773) :=
  ⟨1027, ⟨13, 79, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_774 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 774) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_775 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 775) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_776 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 776) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_777 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 777) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_778 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 778) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_779 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 779) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_780 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 780) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_781 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 781) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_782 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 782) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_783 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 783) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_784 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 784) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_785 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 785) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_786 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 786) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_787 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 787) :=
  ⟨473, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_788 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 788) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_789 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 789) :=
  ⟨481, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_790 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 790) :=
  ⟨629, ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_791 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 791) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_792 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 792) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_793 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 793) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_794 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 794) :=
  ⟨529, ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_795 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 795) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_796 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 796) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_797 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 797) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_798 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 798) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_799 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 799) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_800 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 800) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_801 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 801) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_802 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 802) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_803 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 803) :=
  ⟨1207, ⟨17, 71, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_804 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 804) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_805 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 805) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_806 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 806) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_807 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 807) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_808 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 808) :=
  ⟨803, ⟨11, 73, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_809 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 809) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_810 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 810) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_811 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 811) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_812 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 812) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_813 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 813) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_814 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 814) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_815 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 815) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_816 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 816) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_817 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 817) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_818 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 818) :=
  ⟨481, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_819 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 819) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_820 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 820) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_821 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 821) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_822 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 822) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_823 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 823) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_824 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 824) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_825 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 825) :=
  ⟨533, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_826 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 826) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_827 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 827) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_828 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 828) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_829 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 829) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_830 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 830) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_831 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 831) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_832 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 832) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_833 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 833) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_834 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 834) :=
  ⟨391, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_835 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 835) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_836 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 836) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_837 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 837) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_838 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 838) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_839 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 839) :=
  ⟨949, ⟨13, 73, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_840 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 840) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_841 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 841) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_842 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 842) :=
  ⟨517, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_843 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 843) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_844 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 844) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_845 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 845) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_846 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 846) :=
  ⟨481, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_847 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 847) :=
  ⟨713, ⟨23, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_848 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 848) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_849 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 849) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_850 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 850) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_851 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 851) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_852 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 852) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_853 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 853) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_854 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 854) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_855 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 855) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_856 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 856) :=
  ⟨551, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_857 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 857) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_858 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 858) :=
  ⟨361, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_859 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 859) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_860 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 860) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_861 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 861) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_862 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 862) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_863 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 863) :=
  ⟨391, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_864 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 864) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_865 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 865) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_866 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 866) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_867 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 867) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_868 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 868) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_869 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 869) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_870 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 870) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_871 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 871) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_872 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 872) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_873 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 873) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_874 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 874) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_875 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 875) :=
  ⟨451, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_876 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 876) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_877 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 877) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_878 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 878) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_879 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 879) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_880 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 880) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_881 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 881) :=
  ⟨517, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_882 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 882) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_883 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 883) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_884 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 884) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_885 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 885) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_886 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 886) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_887 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 887) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_888 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 888) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_889 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 889) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_890 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 890) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_891 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 891) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_892 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 892) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_893 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 893) :=
  ⟨493, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_894 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 894) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_895 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 895) :=
  ⟨473, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_896 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 896) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_897 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 897) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_898 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 898) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_899 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 899) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_900 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 900) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩

private theorem block_751_775 (k : ℕ) (hlo : 751 ≤ k) (hhi : k ≤ 775) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_776_800 (k : ℕ) (hlo : 776 ≤ k) (hhi : k ≤ 800) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_801_825 (k : ℕ) (hlo : 801 ≤ k) (hhi : k ≤ 825) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_826_850 (k : ℕ) (hlo : 826 ≤ k) (hhi : k ≤ 850) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_851_875 (k : ℕ) (hlo : 851 ≤ k) (hhi : k ≤ 875) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_876_900 (k : ℕ) (hlo : 876 ≤ k) (hhi : k ≤ 900) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 751 ≤ k) (hN : k ≤ 900) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  rcases Nat.lt_or_ge k 776 with h776 | h776
  · exact block_751_775 k hlo (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge k 801 with h801 | h801
  · exact block_776_800 k h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge k 826 with h826 | h826
  · exact block_801_825 k h801 (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge k 851 with h851 | h851
  · exact block_826_850 k h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge k 876 with h876 | h876
  · exact block_851_875 k h851 (Nat.lt_succ_iff.mp h876)
  exact block_876_900 k h876 hN

def H1 : Prop := ∀ k : ℕ, 750 < k → k ≤ 900 → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

def H2 : Prop := ∀ k : ℕ, 900 < k → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 751 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 900
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
