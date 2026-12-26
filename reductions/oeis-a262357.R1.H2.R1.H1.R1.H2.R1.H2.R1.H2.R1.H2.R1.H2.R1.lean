import OMAReductions.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262357.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a262357

private theorem exists_751 (hpos : 0<751) (h4 : ¬4∣751) (hc : (∀ u v : ℕ, 0<u → 751≠u^2+v^2 ∧ 751≠2*u^2+v^2 ∧ 751≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 751 w x y z :=
  ⟨2, 7, 23, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2701, by norm_num⟩⟩⟩
private theorem exists_752 (hpos : 0<752) (h4 : ¬4∣752) (hc : (∀ u v : ℕ, 0<u → 752≠u^2+v^2 ∧ 752≠2*u^2+v^2 ∧ 752≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 752 w x y z :=
  absurd (by decide) h4
private theorem exists_753 (hpos : 0<753) (h4 : ¬4∣753) (hc : (∀ u v : ℕ, 0<u → 753≠u^2+v^2 ∧ 753≠2*u^2+v^2 ∧ 753≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 753 w x y z :=
  have h := hc 8 25 (by decide)
  absurd rfl (h.2.1 : 753≠2*8^2+25^2)
private theorem exists_754 (hpos : 0<754) (h4 : ¬4∣754) (hc : (∀ u v : ℕ, 0<u → 754≠u^2+v^2 ∧ 754≠2*u^2+v^2 ∧ 754≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 754 w x y z :=
  have h := hc 5 27 (by decide)
  absurd rfl (h.1 : 754≠1*5^2+27^2)
private theorem exists_755 (hpos : 0<755) (h4 : ¬4∣755) (hc : (∀ u v : ℕ, 0<u → 755≠u^2+v^2 ∧ 755≠2*u^2+v^2 ∧ 755≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 755 w x y z :=
  ⟨3, 4, 27, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨342, by norm_num⟩⟩⟩
private theorem exists_756 (hpos : 0<756) (h4 : ¬4∣756) (hc : (∀ u v : ℕ, 0<u → 756≠u^2+v^2 ∧ 756≠2*u^2+v^2 ∧ 756≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 756 w x y z :=
  absurd (by decide) h4
private theorem exists_757 (hpos : 0<757) (h4 : ¬4∣757) (hc : (∀ u v : ℕ, 0<u → 757≠u^2+v^2 ∧ 757≠2*u^2+v^2 ∧ 757≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 757 w x y z :=
  have h := hc 9 26 (by decide)
  absurd rfl (h.1 : 757≠1*9^2+26^2)
private theorem exists_758 (hpos : 0<758) (h4 : ¬4∣758) (hc : (∀ u v : ℕ, 0<u → 758≠u^2+v^2 ∧ 758≠2*u^2+v^2 ∧ 758≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 758 w x y z :=
  have h := hc 19 6 (by decide)
  absurd rfl (h.2.1 : 758≠2*19^2+6^2)
private theorem exists_759 (hpos : 0<759) (h4 : ¬4∣759) (hc : (∀ u v : ℕ, 0<u → 759≠u^2+v^2 ∧ 759≠2*u^2+v^2 ∧ 759≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 759 w x y z :=
  ⟨3, 23, 14, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨959, by norm_num⟩⟩⟩
private theorem exists_760 (hpos : 0<760) (h4 : ¬4∣760) (hc : (∀ u v : ℕ, 0<u → 760≠u^2+v^2 ∧ 760≠2*u^2+v^2 ∧ 760≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 760 w x y z :=
  absurd (by decide) h4
private theorem exists_761 (hpos : 0<761) (h4 : ¬4∣761) (hc : (∀ u v : ℕ, 0<u → 761≠u^2+v^2 ∧ 761≠2*u^2+v^2 ∧ 761≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 761 w x y z :=
  have h := hc 4 27 (by decide)
  absurd rfl (h.2.1 : 761≠2*4^2+27^2)
private theorem exists_762 (hpos : 0<762) (h4 : ¬4∣762) (hc : (∀ u v : ℕ, 0<u → 762≠u^2+v^2 ∧ 762≠2*u^2+v^2 ∧ 762≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 762 w x y z :=
  ⟨1, 0, 19, 20, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3400, by norm_num⟩⟩⟩
private theorem exists_763 (hpos : 0<763) (h4 : ¬4∣763) (hc : (∀ u v : ℕ, 0<u → 763≠u^2+v^2 ∧ 763≠2*u^2+v^2 ∧ 763≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 763 w x y z :=
  ⟨13, 20, 13, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨910, by norm_num⟩⟩⟩
private theorem exists_764 (hpos : 0<764) (h4 : ¬4∣764) (hc : (∀ u v : ℕ, 0<u → 764≠u^2+v^2 ∧ 764≠2*u^2+v^2 ∧ 764≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 764 w x y z :=
  absurd (by decide) h4
private theorem exists_765 (hpos : 0<765) (h4 : ¬4∣765) (hc : (∀ u v : ℕ, 0<u → 765≠u^2+v^2 ∧ 765≠2*u^2+v^2 ∧ 765≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 765 w x y z :=
  have h := hc 6 27 (by decide)
  absurd rfl (h.1 : 765≠1*6^2+27^2)
private theorem exists_766 (hpos : 0<766) (h4 : ¬4∣766) (hc : (∀ u v : ℕ, 0<u → 766≠u^2+v^2 ∧ 766≠2*u^2+v^2 ∧ 766≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 766 w x y z :=
  have h := hc 9 19 (by decide)
  absurd rfl (h.2.2 : 766≠5*9^2+19^2)
private theorem exists_767 (hpos : 0<767) (h4 : ¬4∣767) (hc : (∀ u v : ℕ, 0<u → 767≠u^2+v^2 ∧ 767≠2*u^2+v^2 ∧ 767≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 767 w x y z :=
  ⟨1, 19, 18, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1639, by norm_num⟩⟩⟩
private theorem exists_768 (hpos : 0<768) (h4 : ¬4∣768) (hc : (∀ u v : ℕ, 0<u → 768≠u^2+v^2 ∧ 768≠2*u^2+v^2 ∧ 768≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 768 w x y z :=
  absurd (by decide) h4
private theorem exists_769 (hpos : 0<769) (h4 : ¬4∣769) (hc : (∀ u v : ℕ, 0<u → 769≠u^2+v^2 ∧ 769≠2*u^2+v^2 ∧ 769≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 769 w x y z :=
  have h := hc 12 25 (by decide)
  absurd rfl (h.1 : 769≠1*12^2+25^2)
private theorem exists_770 (hpos : 0<770) (h4 : ¬4∣770) (hc : (∀ u v : ℕ, 0<u → 770≠u^2+v^2 ∧ 770≠2*u^2+v^2 ∧ 770≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 770 w x y z :=
  ⟨2, 6, 1, 27, by unfold P; exact ⟨by norm_num, by norm_num, ⟨342, by norm_num⟩⟩⟩
private theorem exists_771 (hpos : 0<771) (h4 : ¬4∣771) (hc : (∀ u v : ℕ, 0<u → 771≠u^2+v^2 ∧ 771≠2*u^2+v^2 ∧ 771≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 771 w x y z :=
  have h := hc 11 23 (by decide)
  absurd rfl (h.2.1 : 771≠2*11^2+23^2)
private theorem exists_772 (hpos : 0<772) (h4 : ¬4∣772) (hc : (∀ u v : ℕ, 0<u → 772≠u^2+v^2 ∧ 772≠2*u^2+v^2 ∧ 772≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 772 w x y z :=
  absurd (by decide) h4
private theorem exists_773 (hpos : 0<773) (h4 : ¬4∣773) (hc : (∀ u v : ℕ, 0<u → 773≠u^2+v^2 ∧ 773≠2*u^2+v^2 ∧ 773≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 773 w x y z :=
  have h := hc 17 22 (by decide)
  absurd rfl (h.1 : 773≠1*17^2+22^2)
private theorem exists_774 (hpos : 0<774) (h4 : ¬4∣774) (hc : (∀ u v : ℕ, 0<u → 774≠u^2+v^2 ∧ 774≠2*u^2+v^2 ∧ 774≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 774 w x y z :=
  have h := hc 3 27 (by decide)
  absurd rfl (h.2.2 : 774≠5*3^2+27^2)
private theorem exists_775 (hpos : 0<775) (h4 : ¬4∣775) (hc : (∀ u v : ℕ, 0<u → 775≠u^2+v^2 ∧ 775≠2*u^2+v^2 ∧ 775≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 775 w x y z :=
  ⟨2, 11, 5, 25, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1147, by norm_num⟩⟩⟩
private theorem exists_776 (hpos : 0<776) (h4 : ¬4∣776) (hc : (∀ u v : ℕ, 0<u → 776≠u^2+v^2 ∧ 776≠2*u^2+v^2 ∧ 776≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 776 w x y z :=
  absurd (by decide) h4
private theorem exists_777 (hpos : 0<777) (h4 : ¬4∣777) (hc : (∀ u v : ℕ, 0<u → 777≠u^2+v^2 ∧ 777≠2*u^2+v^2 ∧ 777≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 777 w x y z :=
  ⟨4, 26, 2, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨276, by norm_num⟩⟩⟩
private theorem exists_778 (hpos : 0<778) (h4 : ¬4∣778) (hc : (∀ u v : ℕ, 0<u → 778≠u^2+v^2 ∧ 778≠2*u^2+v^2 ∧ 778≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 778 w x y z :=
  have h := hc 7 27 (by decide)
  absurd rfl (h.1 : 778≠1*7^2+27^2)
private theorem exists_779 (hpos : 0<779) (h4 : ¬4∣779) (hc : (∀ u v : ℕ, 0<u → 779≠u^2+v^2 ∧ 779≠2*u^2+v^2 ∧ 779≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 779 w x y z :=
  have h := hc 5 27 (by decide)
  absurd rfl (h.2.1 : 779≠2*5^2+27^2)
private theorem exists_780 (hpos : 0<780) (h4 : ¬4∣780) (hc : (∀ u v : ℕ, 0<u → 780≠u^2+v^2 ∧ 780≠2*u^2+v^2 ∧ 780≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 780 w x y z :=
  absurd (by decide) h4
private theorem exists_781 (hpos : 0<781) (h4 : ¬4∣781) (hc : (∀ u v : ℕ, 0<u → 781≠u^2+v^2 ∧ 781≠2*u^2+v^2 ∧ 781≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 781 w x y z :=
  ⟨4, 27, 6, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨378, by norm_num⟩⟩⟩
private theorem exists_782 (hpos : 0<782) (h4 : ¬4∣782) (hc : (∀ u v : ℕ, 0<u → 782≠u^2+v^2 ∧ 782≠2*u^2+v^2 ∧ 782≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 782 w x y z :=
  ⟨1, 12, 14, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2658, by norm_num⟩⟩⟩
private theorem exists_783 (hpos : 0<783) (h4 : ¬4∣783) (hc : (∀ u v : ℕ, 0<u → 783≠u^2+v^2 ∧ 783≠2*u^2+v^2 ∧ 783≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 783 w x y z :=
  ⟨14, 15, 19, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨695, by norm_num⟩⟩⟩
private theorem exists_784 (hpos : 0<784) (h4 : ¬4∣784) (hc : (∀ u v : ℕ, 0<u → 784≠u^2+v^2 ∧ 784≠2*u^2+v^2 ∧ 784≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 784 w x y z :=
  absurd (by decide) h4
private theorem exists_785 (hpos : 0<785) (h4 : ¬4∣785) (hc : (∀ u v : ℕ, 0<u → 785≠u^2+v^2 ∧ 785≠2*u^2+v^2 ∧ 785≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 785 w x y z :=
  have h := hc 1 28 (by decide)
  absurd rfl (h.1 : 785≠1*1^2+28^2)
private theorem exists_786 (hpos : 0<786) (h4 : ¬4∣786) (hc : (∀ u v : ℕ, 0<u → 786≠u^2+v^2 ∧ 786≠2*u^2+v^2 ∧ 786≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 786 w x y z :=
  have h := hc 1 28 (by decide)
  absurd rfl (h.2.1 : 786≠2*1^2+28^2)
private theorem exists_787 (hpos : 0<787) (h4 : ¬4∣787) (hc : (∀ u v : ℕ, 0<u → 787≠u^2+v^2 ∧ 787≠2*u^2+v^2 ∧ 787≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 787 w x y z :=
  have h := hc 9 25 (by decide)
  absurd rfl (h.2.1 : 787≠2*9^2+25^2)
private theorem exists_788 (hpos : 0<788) (h4 : ¬4∣788) (hc : (∀ u v : ℕ, 0<u → 788≠u^2+v^2 ∧ 788≠2*u^2+v^2 ∧ 788≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 788 w x y z :=
  absurd (by decide) h4
private theorem exists_789 (hpos : 0<789) (h4 : ¬4∣789) (hc : (∀ u v : ℕ, 0<u → 789≠u^2+v^2 ∧ 789≠2*u^2+v^2 ∧ 789≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 789 w x y z :=
  have h := hc 1 28 (by decide)
  absurd rfl (h.2.2 : 789≠5*1^2+28^2)
private theorem exists_790 (hpos : 0<790) (h4 : ¬4∣790) (hc : (∀ u v : ℕ, 0<u → 790≠u^2+v^2 ∧ 790≠2*u^2+v^2 ∧ 790≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 790 w x y z :=
  ⟨3, 21, 12, 14, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1617, by norm_num⟩⟩⟩
private theorem exists_791 (hpos : 0<791) (h4 : ¬4∣791) (hc : (∀ u v : ℕ, 0<u → 791≠u^2+v^2 ∧ 791≠2*u^2+v^2 ∧ 791≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 791 w x y z :=
  ⟨7, 27, 2, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨249, by norm_num⟩⟩⟩
private theorem exists_792 (hpos : 0<792) (h4 : ¬4∣792) (hc : (∀ u v : ℕ, 0<u → 792≠u^2+v^2 ∧ 792≠2*u^2+v^2 ∧ 792≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 792 w x y z :=
  absurd (by decide) h4
private theorem exists_793 (hpos : 0<793) (h4 : ¬4∣793) (hc : (∀ u v : ℕ, 0<u → 793≠u^2+v^2 ∧ 793≠2*u^2+v^2 ∧ 793≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 793 w x y z :=
  have h := hc 3 28 (by decide)
  absurd rfl (h.1 : 793≠1*3^2+28^2)
private theorem exists_794 (hpos : 0<794) (h4 : ¬4∣794) (hc : (∀ u v : ℕ, 0<u → 794≠u^2+v^2 ∧ 794≠2*u^2+v^2 ∧ 794≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 794 w x y z :=
  have h := hc 13 25 (by decide)
  absurd rfl (h.1 : 794≠1*13^2+25^2)
private theorem exists_795 (hpos : 0<795) (h4 : ¬4∣795) (hc : (∀ u v : ℕ, 0<u → 795≠u^2+v^2 ∧ 795≠2*u^2+v^2 ∧ 795≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 795 w x y z :=
  ⟨3, 28, 1, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨106, by norm_num⟩⟩⟩
private theorem exists_796 (hpos : 0<796) (h4 : ¬4∣796) (hc : (∀ u v : ℕ, 0<u → 796≠u^2+v^2 ∧ 796≠2*u^2+v^2 ∧ 796≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 796 w x y z :=
  absurd (by decide) h4
private theorem exists_797 (hpos : 0<797) (h4 : ¬4∣797) (hc : (∀ u v : ℕ, 0<u → 797≠u^2+v^2 ∧ 797≠2*u^2+v^2 ∧ 797≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 797 w x y z :=
  have h := hc 11 26 (by decide)
  absurd rfl (h.1 : 797≠1*11^2+26^2)
private theorem exists_798 (hpos : 0<798) (h4 : ¬4∣798) (hc : (∀ u v : ℕ, 0<u → 798≠u^2+v^2 ∧ 798≠2*u^2+v^2 ∧ 798≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 798 w x y z :=
  ⟨3, 17, 20, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1949, by norm_num⟩⟩⟩
private theorem exists_799 (hpos : 0<799) (h4 : ¬4∣799) (hc : (∀ u v : ℕ, 0<u → 799≠u^2+v^2 ∧ 799≠2*u^2+v^2 ∧ 799≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 799 w x y z :=
  ⟨14, 17, 5, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1343, by norm_num⟩⟩⟩
private theorem exists_800 (hpos : 0<800) (h4 : ¬4∣800) (hc : (∀ u v : ℕ, 0<u → 800≠u^2+v^2 ∧ 800≠2*u^2+v^2 ∧ 800≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 800 w x y z :=
  absurd (by decide) h4
private theorem exists_801 (hpos : 0<801) (h4 : ¬4∣801) (hc : (∀ u v : ℕ, 0<u → 801≠u^2+v^2 ∧ 801≠2*u^2+v^2 ∧ 801≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 801 w x y z :=
  have h := hc 5 26 (by decide)
  absurd rfl (h.2.2 : 801≠5*5^2+26^2)
private theorem exists_802 (hpos : 0<802) (h4 : ¬4∣802) (hc : (∀ u v : ℕ, 0<u → 802≠u^2+v^2 ∧ 802≠2*u^2+v^2 ∧ 802≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 802 w x y z :=
  have h := hc 3 28 (by decide)
  absurd rfl (h.2.1 : 802≠2*3^2+28^2)
private theorem exists_803 (hpos : 0<803) (h4 : ¬4∣803) (hc : (∀ u v : ℕ, 0<u → 803≠u^2+v^2 ∧ 803≠2*u^2+v^2 ∧ 803≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 803 w x y z :=
  have h := hc 17 15 (by decide)
  absurd rfl (h.2.1 : 803≠2*17^2+15^2)
private theorem exists_804 (hpos : 0<804) (h4 : ¬4∣804) (hc : (∀ u v : ℕ, 0<u → 804≠u^2+v^2 ∧ 804≠2*u^2+v^2 ∧ 804≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 804 w x y z :=
  absurd (by decide) h4
private theorem exists_805 (hpos : 0<805) (h4 : ¬4∣805) (hc : (∀ u v : ℕ, 0<u → 805≠u^2+v^2 ∧ 805≠2*u^2+v^2 ∧ 805≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 805 w x y z :=
  have h := hc 6 25 (by decide)
  absurd rfl (h.2.2 : 805≠5*6^2+25^2)
private theorem exists_806 (hpos : 0<806) (h4 : ¬4∣806) (hc : (∀ u v : ℕ, 0<u → 806≠u^2+v^2 ∧ 806≠2*u^2+v^2 ∧ 806≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 806 w x y z :=
  ⟨2, 19, 21, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨893, by norm_num⟩⟩⟩
private theorem exists_807 (hpos : 0<807) (h4 : ¬4∣807) (hc : (∀ u v : ℕ, 0<u → 807≠u^2+v^2 ∧ 807≠2*u^2+v^2 ∧ 807≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 807 w x y z :=
  ⟨14, 7, 11, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2457, by norm_num⟩⟩⟩
private theorem exists_808 (hpos : 0<808) (h4 : ¬4∣808) (hc : (∀ u v : ℕ, 0<u → 808≠u^2+v^2 ∧ 808≠2*u^2+v^2 ∧ 808≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 808 w x y z :=
  absurd (by decide) h4
private theorem exists_809 (hpos : 0<809) (h4 : ¬4∣809) (hc : (∀ u v : ℕ, 0<u → 809≠u^2+v^2 ∧ 809≠2*u^2+v^2 ∧ 809≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 809 w x y z :=
  have h := hc 4 27 (by decide)
  absurd rfl (h.2.2 : 809≠5*4^2+27^2)
private theorem exists_810 (hpos : 0<810) (h4 : ¬4∣810) (hc : (∀ u v : ℕ, 0<u → 810≠u^2+v^2 ∧ 810≠2*u^2+v^2 ∧ 810≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 810 w x y z :=
  have h := hc 9 27 (by decide)
  absurd rfl (h.1 : 810≠1*9^2+27^2)
private theorem exists_811 (hpos : 0<811) (h4 : ¬4∣811) (hc : (∀ u v : ℕ, 0<u → 811≠u^2+v^2 ∧ 811≠2*u^2+v^2 ∧ 811≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 811 w x y z :=
  have h := hc 15 19 (by decide)
  absurd rfl (h.2.1 : 811≠2*15^2+19^2)
private theorem exists_812 (hpos : 0<812) (h4 : ¬4∣812) (hc : (∀ u v : ℕ, 0<u → 812≠u^2+v^2 ∧ 812≠2*u^2+v^2 ∧ 812≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 812 w x y z :=
  absurd (by decide) h4
private theorem exists_813 (hpos : 0<813) (h4 : ¬4∣813) (hc : (∀ u v : ℕ, 0<u → 813≠u^2+v^2 ∧ 813≠2*u^2+v^2 ∧ 813≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 813 w x y z :=
  ⟨3, 20, 2, 20, by unfold P; exact ⟨by norm_num, by norm_num, ⟨460, by norm_num⟩⟩⟩
private theorem exists_814 (hpos : 0<814) (h4 : ¬4∣814) (hc : (∀ u v : ℕ, 0<u → 814≠u^2+v^2 ∧ 814≠2*u^2+v^2 ∧ 814≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 814 w x y z :=
  ⟨1, 28, 2, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨158, by norm_num⟩⟩⟩
private theorem exists_815 (hpos : 0<815) (h4 : ¬4∣815) (hc : (∀ u v : ℕ, 0<u → 815≠u^2+v^2 ∧ 815≠2*u^2+v^2 ∧ 815≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 815 w x y z :=
  ⟨1, 27, 2, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨207, by norm_num⟩⟩⟩
private theorem exists_816 (hpos : 0<816) (h4 : ¬4∣816) (hc : (∀ u v : ℕ, 0<u → 816≠u^2+v^2 ∧ 816≠2*u^2+v^2 ∧ 816≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 816 w x y z :=
  absurd (by decide) h4
private theorem exists_817 (hpos : 0<817) (h4 : ¬4∣817) (hc : (∀ u v : ℕ, 0<u → 817≠u^2+v^2 ∧ 817≠2*u^2+v^2 ∧ 817≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 817 w x y z :=
  have h := hc 12 23 (by decide)
  absurd rfl (h.2.1 : 817≠2*12^2+23^2)
private theorem exists_818 (hpos : 0<818) (h4 : ¬4∣818) (hc : (∀ u v : ℕ, 0<u → 818≠u^2+v^2 ∧ 818≠2*u^2+v^2 ∧ 818≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 818 w x y z :=
  have h := hc 11 24 (by decide)
  absurd rfl (h.2.1 : 818≠2*11^2+24^2)
private theorem exists_819 (hpos : 0<819) (h4 : ¬4∣819) (hc : (∀ u v : ℕ, 0<u → 819≠u^2+v^2 ∧ 819≠2*u^2+v^2 ∧ 819≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 819 w x y z :=
  ⟨1, 24, 11, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1234, by norm_num⟩⟩⟩
private theorem exists_820 (hpos : 0<820) (h4 : ¬4∣820) (hc : (∀ u v : ℕ, 0<u → 820≠u^2+v^2 ∧ 820≠2*u^2+v^2 ∧ 820≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 820 w x y z :=
  absurd (by decide) h4
private theorem exists_821 (hpos : 0<821) (h4 : ¬4∣821) (hc : (∀ u v : ℕ, 0<u → 821≠u^2+v^2 ∧ 821≠2*u^2+v^2 ∧ 821≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 821 w x y z :=
  have h := hc 7 24 (by decide)
  absurd rfl (h.2.2 : 821≠5*7^2+24^2)
private theorem exists_822 (hpos : 0<822) (h4 : ¬4∣822) (hc : (∀ u v : ℕ, 0<u → 822≠u^2+v^2 ∧ 822≠2*u^2+v^2 ∧ 822≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 822 w x y z :=
  have h := hc 13 22 (by decide)
  absurd rfl (h.2.1 : 822≠2*13^2+22^2)
private theorem exists_823 (hpos : 0<823) (h4 : ¬4∣823) (hc : (∀ u v : ℕ, 0<u → 823≠u^2+v^2 ∧ 823≠2*u^2+v^2 ∧ 823≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 823 w x y z :=
  ⟨1, 5, 26, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2575, by norm_num⟩⟩⟩
private theorem exists_824 (hpos : 0<824) (h4 : ¬4∣824) (hc : (∀ u v : ℕ, 0<u → 824≠u^2+v^2 ∧ 824≠2*u^2+v^2 ∧ 824≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 824 w x y z :=
  absurd (by decide) h4
private theorem exists_825 (hpos : 0<825) (h4 : ¬4∣825) (hc : (∀ u v : ℕ, 0<u → 825≠u^2+v^2 ∧ 825≠2*u^2+v^2 ∧ 825≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 825 w x y z :=
  have h := hc 10 25 (by decide)
  absurd rfl (h.2.1 : 825≠2*10^2+25^2)
private theorem exists_826 (hpos : 0<826) (h4 : ¬4∣826) (hc : (∀ u v : ℕ, 0<u → 826≠u^2+v^2 ∧ 826≠2*u^2+v^2 ∧ 826≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 826 w x y z :=
  ⟨2, 22, 13, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1646, by norm_num⟩⟩⟩
private theorem exists_827 (hpos : 0<827) (h4 : ¬4∣827) (hc : (∀ u v : ℕ, 0<u → 827≠u^2+v^2 ∧ 827≠2*u^2+v^2 ∧ 827≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 827 w x y z :=
  have h := hc 7 27 (by decide)
  absurd rfl (h.2.1 : 827≠2*7^2+27^2)
private theorem exists_828 (hpos : 0<828) (h4 : ¬4∣828) (hc : (∀ u v : ℕ, 0<u → 828≠u^2+v^2 ∧ 828≠2*u^2+v^2 ∧ 828≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 828 w x y z :=
  absurd (by decide) h4
private theorem exists_829 (hpos : 0<829) (h4 : ¬4∣829) (hc : (∀ u v : ℕ, 0<u → 829≠u^2+v^2 ∧ 829≠2*u^2+v^2 ∧ 829≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 829 w x y z :=
  have h := hc 3 28 (by decide)
  absurd rfl (h.2.2 : 829≠5*3^2+28^2)
private theorem exists_830 (hpos : 0<830) (h4 : ¬4∣830) (hc : (∀ u v : ℕ, 0<u → 830≠u^2+v^2 ∧ 830≠2*u^2+v^2 ∧ 830≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 830 w x y z :=
  have h := hc 11 15 (by decide)
  absurd rfl (h.2.2 : 830≠5*11^2+15^2)
private theorem exists_831 (hpos : 0<831) (h4 : ¬4∣831) (hc : (∀ u v : ℕ, 0<u → 831≠u^2+v^2 ∧ 831≠2*u^2+v^2 ∧ 831≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 831 w x y z :=
  ⟨9, 5, 10, 25, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2455, by norm_num⟩⟩⟩
private theorem exists_832 (hpos : 0<832) (h4 : ¬4∣832) (hc : (∀ u v : ℕ, 0<u → 832≠u^2+v^2 ∧ 832≠2*u^2+v^2 ∧ 832≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 832 w x y z :=
  absurd (by decide) h4
private theorem exists_833 (hpos : 0<833) (h4 : ¬4∣833) (hc : (∀ u v : ℕ, 0<u → 833≠u^2+v^2 ∧ 833≠2*u^2+v^2 ∧ 833≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 833 w x y z :=
  have h := hc 7 28 (by decide)
  absurd rfl (h.1 : 833≠1*7^2+28^2)
private theorem exists_834 (hpos : 0<834) (h4 : ¬4∣834) (hc : (∀ u v : ℕ, 0<u → 834≠u^2+v^2 ∧ 834≠2*u^2+v^2 ∧ 834≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 834 w x y z :=
  have h := hc 5 28 (by decide)
  absurd rfl (h.2.1 : 834≠2*5^2+28^2)
private theorem exists_835 (hpos : 0<835) (h4 : ¬4∣835) (hc : (∀ u v : ℕ, 0<u → 835≠u^2+v^2 ∧ 835≠2*u^2+v^2 ∧ 835≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 835 w x y z :=
  ⟨1, 28, 1, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨98, by norm_num⟩⟩⟩
private theorem exists_836 (hpos : 0<836) (h4 : ¬4∣836) (hc : (∀ u v : ℕ, 0<u → 836≠u^2+v^2 ∧ 836≠2*u^2+v^2 ∧ 836≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 836 w x y z :=
  absurd (by decide) h4
private theorem exists_837 (hpos : 0<837) (h4 : ¬4∣837) (hc : (∀ u v : ℕ, 0<u → 837≠u^2+v^2 ∧ 837≠2*u^2+v^2 ∧ 837≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 837 w x y z :=
  ⟨2, 1, 24, 16, by unfold P; exact ⟨by norm_num, by norm_num, ⟨3438, by norm_num⟩⟩⟩
private theorem exists_838 (hpos : 0<838) (h4 : ¬4∣838) (hc : (∀ u v : ℕ, 0<u → 838≠u^2+v^2 ∧ 838≠2*u^2+v^2 ∧ 838≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 838 w x y z :=
  have h := hc 9 26 (by decide)
  absurd rfl (h.2.1 : 838≠2*9^2+26^2)
private theorem exists_839 (hpos : 0<839) (h4 : ¬4∣839) (hc : (∀ u v : ℕ, 0<u → 839≠u^2+v^2 ∧ 839≠2*u^2+v^2 ∧ 839≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 839 w x y z :=
  ⟨5, 27, 2, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨315, by norm_num⟩⟩⟩
private theorem exists_840 (hpos : 0<840) (h4 : ¬4∣840) (hc : (∀ u v : ℕ, 0<u → 840≠u^2+v^2 ∧ 840≠2*u^2+v^2 ∧ 840≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 840 w x y z :=
  absurd (by decide) h4
private theorem exists_841 (hpos : 0<841) (h4 : ¬4∣841) (hc : (∀ u v : ℕ, 0<u → 841≠u^2+v^2 ∧ 841≠2*u^2+v^2 ∧ 841≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 841 w x y z :=
  have h := hc 12 11 (by decide)
  absurd rfl (h.2.2 : 841≠5*12^2+11^2)
private theorem exists_842 (hpos : 0<842) (h4 : ¬4∣842) (hc : (∀ u v : ℕ, 0<u → 842≠u^2+v^2 ∧ 842≠2*u^2+v^2 ∧ 842≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 842 w x y z :=
  have h := hc 1 29 (by decide)
  absurd rfl (h.1 : 842≠1*1^2+29^2)
private theorem exists_843 (hpos : 0<843) (h4 : ¬4∣843) (hc : (∀ u v : ℕ, 0<u → 843≠u^2+v^2 ∧ 843≠2*u^2+v^2 ∧ 843≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 843 w x y z :=
  have h := hc 1 29 (by decide)
  absurd rfl (h.2.1 : 843≠2*1^2+29^2)
private theorem exists_844 (hpos : 0<844) (h4 : ¬4∣844) (hc : (∀ u v : ℕ, 0<u → 844≠u^2+v^2 ∧ 844≠2*u^2+v^2 ∧ 844≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 844 w x y z :=
  absurd (by decide) h4
private theorem exists_845 (hpos : 0<845) (h4 : ¬4∣845) (hc : (∀ u v : ℕ, 0<u → 845≠u^2+v^2 ∧ 845≠2*u^2+v^2 ∧ 845≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 845 w x y z :=
  have h := hc 2 29 (by decide)
  absurd rfl (h.1 : 845≠1*2^2+29^2)
private theorem exists_846 (hpos : 0<846) (h4 : ¬4∣846) (hc : (∀ u v : ℕ, 0<u → 846≠u^2+v^2 ∧ 846≠2*u^2+v^2 ∧ 846≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 846 w x y z :=
  have h := hc 1 29 (by decide)
  absurd rfl (h.2.2 : 846≠5*1^2+29^2)
private theorem exists_847 (hpos : 0<847) (h4 : ¬4∣847) (hc : (∀ u v : ℕ, 0<u → 847≠u^2+v^2 ∧ 847≠2*u^2+v^2 ∧ 847≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 847 w x y z :=
  ⟨5, 19, 10, 19, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1805, by norm_num⟩⟩⟩
private theorem exists_848 (hpos : 0<848) (h4 : ¬4∣848) (hc : (∀ u v : ℕ, 0<u → 848≠u^2+v^2 ∧ 848≠2*u^2+v^2 ∧ 848≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 848 w x y z :=
  absurd (by decide) h4
private theorem exists_849 (hpos : 0<849) (h4 : ¬4∣849) (hc : (∀ u v : ℕ, 0<u → 849≠u^2+v^2 ∧ 849≠2*u^2+v^2 ∧ 849≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 849 w x y z :=
  have h := hc 2 29 (by decide)
  absurd rfl (h.2.1 : 849≠2*2^2+29^2)
private theorem exists_850 (hpos : 0<850) (h4 : ¬4∣850) (hc : (∀ u v : ℕ, 0<u → 850≠u^2+v^2 ∧ 850≠2*u^2+v^2 ∧ 850≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 850 w x y z :=
  have h := hc 3 29 (by decide)
  absurd rfl (h.1 : 850≠1*3^2+29^2)
private theorem exists_851 (hpos : 0<851) (h4 : ¬4∣851) (hc : (∀ u v : ℕ, 0<u → 851≠u^2+v^2 ∧ 851≠2*u^2+v^2 ∧ 851≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 851 w x y z :=
  ⟨1, 24, 7, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1014, by norm_num⟩⟩⟩
private theorem exists_852 (hpos : 0<852) (h4 : ¬4∣852) (hc : (∀ u v : ℕ, 0<u → 852≠u^2+v^2 ∧ 852≠2*u^2+v^2 ∧ 852≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 852 w x y z :=
  absurd (by decide) h4
private theorem exists_853 (hpos : 0<853) (h4 : ¬4∣853) (hc : (∀ u v : ℕ, 0<u → 853≠u^2+v^2 ∧ 853≠2*u^2+v^2 ∧ 853≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 853 w x y z :=
  have h := hc 18 23 (by decide)
  absurd rfl (h.1 : 853≠1*18^2+23^2)
private theorem exists_854 (hpos : 0<854) (h4 : ¬4∣854) (hc : (∀ u v : ℕ, 0<u → 854≠u^2+v^2 ∧ 854≠2*u^2+v^2 ∧ 854≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 854 w x y z :=
  have h := hc 5 27 (by decide)
  absurd rfl (h.2.2 : 854≠5*5^2+27^2)
private theorem exists_855 (hpos : 0<855) (h4 : ¬4∣855) (hc : (∀ u v : ℕ, 0<u → 855≠u^2+v^2 ∧ 855≠2*u^2+v^2 ∧ 855≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 855 w x y z :=
  ⟨2, 27, 1, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨161, by norm_num⟩⟩⟩
private theorem exists_856 (hpos : 0<856) (h4 : ¬4∣856) (hc : (∀ u v : ℕ, 0<u → 856≠u^2+v^2 ∧ 856≠2*u^2+v^2 ∧ 856≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 856 w x y z :=
  absurd (by decide) h4
private theorem exists_857 (hpos : 0<857) (h4 : ¬4∣857) (hc : (∀ u v : ℕ, 0<u → 857≠u^2+v^2 ∧ 857≠2*u^2+v^2 ∧ 857≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 857 w x y z :=
  have h := hc 4 29 (by decide)
  absurd rfl (h.1 : 857≠1*4^2+29^2)
private theorem exists_858 (hpos : 0<858) (h4 : ¬4∣858) (hc : (∀ u v : ℕ, 0<u → 858≠u^2+v^2 ∧ 858≠2*u^2+v^2 ∧ 858≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 858 w x y z :=
  ⟨1, 21, 20, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1181, by norm_num⟩⟩⟩
private theorem exists_859 (hpos : 0<859) (h4 : ¬4∣859) (hc : (∀ u v : ℕ, 0<u → 859≠u^2+v^2 ∧ 859≠2*u^2+v^2 ∧ 859≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 859 w x y z :=
  have h := hc 3 29 (by decide)
  absurd rfl (h.2.1 : 859≠2*3^2+29^2)
private theorem exists_860 (hpos : 0<860) (h4 : ¬4∣860) (hc : (∀ u v : ℕ, 0<u → 860≠u^2+v^2 ∧ 860≠2*u^2+v^2 ∧ 860≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 860 w x y z :=
  absurd (by decide) h4
private theorem exists_861 (hpos : 0<861) (h4 : ¬4∣861) (hc : (∀ u v : ℕ, 0<u → 861≠u^2+v^2 ∧ 861≠2*u^2+v^2 ∧ 861≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 861 w x y z :=
  have h := hc 2 29 (by decide)
  absurd rfl (h.2.2 : 861≠5*2^2+29^2)
private theorem exists_862 (hpos : 0<862) (h4 : ¬4∣862) (hc : (∀ u v : ℕ, 0<u → 862≠u^2+v^2 ∧ 862≠2*u^2+v^2 ∧ 862≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 862 w x y z :=
  ⟨1, 19, 20, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1981, by norm_num⟩⟩⟩
private theorem exists_863 (hpos : 0<863) (h4 : ¬4∣863) (hc : (∀ u v : ℕ, 0<u → 863≠u^2+v^2 ∧ 863≠2*u^2+v^2 ∧ 863≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 863 w x y z :=
  ⟨2, 27, 7, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨711, by norm_num⟩⟩⟩
private theorem exists_864 (hpos : 0<864) (h4 : ¬4∣864) (hc : (∀ u v : ℕ, 0<u → 864≠u^2+v^2 ∧ 864≠2*u^2+v^2 ∧ 864≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 864 w x y z :=
  absurd (by decide) h4
private theorem exists_865 (hpos : 0<865) (h4 : ¬4∣865) (hc : (∀ u v : ℕ, 0<u → 865≠u^2+v^2 ∧ 865≠2*u^2+v^2 ∧ 865≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 865 w x y z :=
  have h := hc 9 28 (by decide)
  absurd rfl (h.1 : 865≠1*9^2+28^2)
private theorem exists_866 (hpos : 0<866) (h4 : ¬4∣866) (hc : (∀ u v : ℕ, 0<u → 866≠u^2+v^2 ∧ 866≠2*u^2+v^2 ∧ 866≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 866 w x y z :=
  have h := hc 5 29 (by decide)
  absurd rfl (h.1 : 866≠1*5^2+29^2)
private theorem exists_867 (hpos : 0<867) (h4 : ¬4∣867) (hc : (∀ u v : ℕ, 0<u → 867≠u^2+v^2 ∧ 867≠2*u^2+v^2 ∧ 867≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 867 w x y z :=
  have h := hc 11 25 (by decide)
  absurd rfl (h.2.1 : 867≠2*11^2+25^2)
private theorem exists_868 (hpos : 0<868) (h4 : ¬4∣868) (hc : (∀ u v : ℕ, 0<u → 868≠u^2+v^2 ∧ 868≠2*u^2+v^2 ∧ 868≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 868 w x y z :=
  absurd (by decide) h4
private theorem exists_869 (hpos : 0<869) (h4 : ¬4∣869) (hc : (∀ u v : ℕ, 0<u → 869≠u^2+v^2 ∧ 869≠2*u^2+v^2 ∧ 869≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 869 w x y z :=
  ⟨6, 28, 0, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨252, by norm_num⟩⟩⟩
private theorem exists_870 (hpos : 0<870) (h4 : ¬4∣870) (hc : (∀ u v : ℕ, 0<u → 870≠u^2+v^2 ∧ 870≠2*u^2+v^2 ∧ 870≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 870 w x y z :=
  have h := hc 7 25 (by decide)
  absurd rfl (h.2.2 : 870≠5*7^2+25^2)
private theorem exists_871 (hpos : 0<871) (h4 : ¬4∣871) (hc : (∀ u v : ℕ, 0<u → 871≠u^2+v^2 ∧ 871≠2*u^2+v^2 ∧ 871≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 871 w x y z :=
  ⟨2, 17, 17, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2669, by norm_num⟩⟩⟩
private theorem exists_872 (hpos : 0<872) (h4 : ¬4∣872) (hc : (∀ u v : ℕ, 0<u → 872≠u^2+v^2 ∧ 872≠2*u^2+v^2 ∧ 872≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 872 w x y z :=
  absurd (by decide) h4
private theorem exists_873 (hpos : 0<873) (h4 : ¬4∣873) (hc : (∀ u v : ℕ, 0<u → 873≠u^2+v^2 ∧ 873≠2*u^2+v^2 ∧ 873≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 873 w x y z :=
  have h := hc 4 29 (by decide)
  absurd rfl (h.2.1 : 873≠2*4^2+29^2)
private theorem exists_874 (hpos : 0<874) (h4 : ¬4∣874) (hc : (∀ u v : ℕ, 0<u → 874≠u^2+v^2 ∧ 874≠2*u^2+v^2 ∧ 874≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 874 w x y z :=
  ⟨5, 20, 20, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1550, by norm_num⟩⟩⟩
private theorem exists_875 (hpos : 0<875) (h4 : ¬4∣875) (hc : (∀ u v : ℕ, 0<u → 875≠u^2+v^2 ∧ 875≠2*u^2+v^2 ∧ 875≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 875 w x y z :=
  ⟨5, 20, 15, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2150, by norm_num⟩⟩⟩
private theorem exists_876 (hpos : 0<876) (h4 : ¬4∣876) (hc : (∀ u v : ℕ, 0<u → 876≠u^2+v^2 ∧ 876≠2*u^2+v^2 ∧ 876≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 876 w x y z :=
  absurd (by decide) h4
private theorem exists_877 (hpos : 0<877) (h4 : ¬4∣877) (hc : (∀ u v : ℕ, 0<u → 877≠u^2+v^2 ∧ 877≠2*u^2+v^2 ∧ 877≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 877 w x y z :=
  have h := hc 6 29 (by decide)
  absurd rfl (h.1 : 877≠1*6^2+29^2)
private theorem exists_878 (hpos : 0<878) (h4 : ¬4∣878) (hc : (∀ u v : ℕ, 0<u → 878≠u^2+v^2 ∧ 878≠2*u^2+v^2 ∧ 878≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 878 w x y z :=
  ⟨3, 25, 12, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1275, by norm_num⟩⟩⟩
private theorem exists_879 (hpos : 0<879) (h4 : ¬4∣879) (hc : (∀ u v : ℕ, 0<u → 879≠u^2+v^2 ∧ 879≠2*u^2+v^2 ∧ 879≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 879 w x y z :=
  ⟨7, 15, 22, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2315, by norm_num⟩⟩⟩
private theorem exists_880 (hpos : 0<880) (h4 : ¬4∣880) (hc : (∀ u v : ℕ, 0<u → 880≠u^2+v^2 ∧ 880≠2*u^2+v^2 ∧ 880≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 880 w x y z :=
  absurd (by decide) h4
private theorem exists_881 (hpos : 0<881) (h4 : ¬4∣881) (hc : (∀ u v : ℕ, 0<u → 881≠u^2+v^2 ∧ 881≠2*u^2+v^2 ∧ 881≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 881 w x y z :=
  have h := hc 13 6 (by decide)
  absurd rfl (h.2.2 : 881≠5*13^2+6^2)
private theorem exists_882 (hpos : 0<882) (h4 : ¬4∣882) (hc : (∀ u v : ℕ, 0<u → 882≠u^2+v^2 ∧ 882≠2*u^2+v^2 ∧ 882≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 882 w x y z :=
  have h := hc 7 28 (by decide)
  absurd rfl (h.2.1 : 882≠2*7^2+28^2)
private theorem exists_883 (hpos : 0<883) (h4 : ¬4∣883) (hc : (∀ u v : ℕ, 0<u → 883≠u^2+v^2 ∧ 883≠2*u^2+v^2 ∧ 883≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 883 w x y z :=
  have h := hc 21 1 (by decide)
  absurd rfl (h.2.1 : 883≠2*21^2+1^2)
private theorem exists_884 (hpos : 0<884) (h4 : ¬4∣884) (hc : (∀ u v : ℕ, 0<u → 884≠u^2+v^2 ∧ 884≠2*u^2+v^2 ∧ 884≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 884 w x y z :=
  absurd (by decide) h4
private theorem exists_885 (hpos : 0<885) (h4 : ¬4∣885) (hc : (∀ u v : ℕ, 0<u → 885≠u^2+v^2 ∧ 885≠2*u^2+v^2 ∧ 885≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 885 w x y z :=
  ⟨3, 22, 14, 14, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1894, by norm_num⟩⟩⟩
private theorem exists_886 (hpos : 0<886) (h4 : ¬4∣886) (hc : (∀ u v : ℕ, 0<u → 886≠u^2+v^2 ∧ 886≠2*u^2+v^2 ∧ 886≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 886 w x y z :=
  have h := hc 3 29 (by decide)
  absurd rfl (h.2.2 : 886≠5*3^2+29^2)
private theorem exists_887 (hpos : 0<887) (h4 : ¬4∣887) (hc : (∀ u v : ℕ, 0<u → 887≠u^2+v^2 ∧ 887≠2*u^2+v^2 ∧ 887≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 887 w x y z :=
  ⟨1, 21, 2, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨399, by norm_num⟩⟩⟩
private theorem exists_888 (hpos : 0<888) (h4 : ¬4∣888) (hc : (∀ u v : ℕ, 0<u → 888≠u^2+v^2 ∧ 888≠2*u^2+v^2 ∧ 888≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 888 w x y z :=
  absurd (by decide) h4
private theorem exists_889 (hpos : 0<889) (h4 : ¬4∣889) (hc : (∀ u v : ℕ, 0<u → 889≠u^2+v^2 ∧ 889≠2*u^2+v^2 ∧ 889≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 889 w x y z :=
  have h := hc 9 22 (by decide)
  absurd rfl (h.2.2 : 889≠5*9^2+22^2)
private theorem exists_890 (hpos : 0<890) (h4 : ¬4∣890) (hc : (∀ u v : ℕ, 0<u → 890≠u^2+v^2 ∧ 890≠2*u^2+v^2 ∧ 890≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 890 w x y z :=
  have h := hc 7 29 (by decide)
  absurd rfl (h.1 : 890≠1*7^2+29^2)
private theorem exists_891 (hpos : 0<891) (h4 : ¬4∣891) (hc : (∀ u v : ℕ, 0<u → 891≠u^2+v^2 ∧ 891≠2*u^2+v^2 ∧ 891≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 891 w x y z :=
  have h := hc 5 29 (by decide)
  absurd rfl (h.2.1 : 891≠2*5^2+29^2)
private theorem exists_892 (hpos : 0<892) (h4 : ¬4∣892) (hc : (∀ u v : ℕ, 0<u → 892≠u^2+v^2 ∧ 892≠2*u^2+v^2 ∧ 892≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 892 w x y z :=
  absurd (by decide) h4
private theorem exists_893 (hpos : 0<893) (h4 : ¬4∣893) (hc : (∀ u v : ℕ, 0<u → 893≠u^2+v^2 ∧ 893≠2*u^2+v^2 ∧ 893≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 893 w x y z :=
  ⟨4, 0, 29, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1560, by norm_num⟩⟩⟩
private theorem exists_894 (hpos : 0<894) (h4 : ¬4∣894) (hc : (∀ u v : ℕ, 0<u → 894≠u^2+v^2 ∧ 894≠2*u^2+v^2 ∧ 894≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 894 w x y z :=
  have h := hc 11 17 (by decide)
  absurd rfl (h.2.2 : 894≠5*11^2+17^2)
private theorem exists_895 (hpos : 0<895) (h4 : ¬4∣895) (hc : (∀ u v : ℕ, 0<u → 895≠u^2+v^2 ∧ 895≠2*u^2+v^2 ∧ 895≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 895 w x y z :=
  ⟨3, 21, 2, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨483, by norm_num⟩⟩⟩
private theorem exists_896 (hpos : 0<896) (h4 : ¬4∣896) (hc : (∀ u v : ℕ, 0<u → 896≠u^2+v^2 ∧ 896≠2*u^2+v^2 ∧ 896≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 896 w x y z :=
  absurd (by decide) h4
private theorem exists_897 (hpos : 0<897) (h4 : ¬4∣897) (hc : (∀ u v : ℕ, 0<u → 897≠u^2+v^2 ∧ 897≠2*u^2+v^2 ∧ 897≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 897 w x y z :=
  ⟨2, 28, 10, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨684, by norm_num⟩⟩⟩
private theorem exists_898 (hpos : 0<898) (h4 : ¬4∣898) (hc : (∀ u v : ℕ, 0<u → 898≠u^2+v^2 ∧ 898≠2*u^2+v^2 ∧ 898≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 898 w x y z :=
  have h := hc 13 27 (by decide)
  absurd rfl (h.1 : 898≠1*13^2+27^2)
private theorem exists_899 (hpos : 0<899) (h4 : ¬4∣899) (hc : (∀ u v : ℕ, 0<u → 899≠u^2+v^2 ∧ 899≠2*u^2+v^2 ∧ 899≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 899 w x y z :=
  ⟨21, 4, 21, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨294, by norm_num⟩⟩⟩
private theorem exists_900 (hpos : 0<900) (h4 : ¬4∣900) (hc : (∀ u v : ℕ, 0<u → 900≠u^2+v^2 ∧ 900≠2*u^2+v^2 ∧ 900≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 900 w x y z :=
  absurd (by decide) h4

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_751 h0 h1 h2
  · exact exists_752 h0 h1 h2
  · exact exists_753 h0 h1 h2
  · exact exists_754 h0 h1 h2
  · exact exists_755 h0 h1 h2
  · exact exists_756 h0 h1 h2
  · exact exists_757 h0 h1 h2
  · exact exists_758 h0 h1 h2
  · exact exists_759 h0 h1 h2
  · exact exists_760 h0 h1 h2
  · exact exists_761 h0 h1 h2
  · exact exists_762 h0 h1 h2
  · exact exists_763 h0 h1 h2
  · exact exists_764 h0 h1 h2
  · exact exists_765 h0 h1 h2
  · exact exists_766 h0 h1 h2
  · exact exists_767 h0 h1 h2
  · exact exists_768 h0 h1 h2
  · exact exists_769 h0 h1 h2
  · exact exists_770 h0 h1 h2
  · exact exists_771 h0 h1 h2
  · exact exists_772 h0 h1 h2
  · exact exists_773 h0 h1 h2
  · exact exists_774 h0 h1 h2
  · exact exists_775 h0 h1 h2
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_776 h0 h1 h2
  · exact exists_777 h0 h1 h2
  · exact exists_778 h0 h1 h2
  · exact exists_779 h0 h1 h2
  · exact exists_780 h0 h1 h2
  · exact exists_781 h0 h1 h2
  · exact exists_782 h0 h1 h2
  · exact exists_783 h0 h1 h2
  · exact exists_784 h0 h1 h2
  · exact exists_785 h0 h1 h2
  · exact exists_786 h0 h1 h2
  · exact exists_787 h0 h1 h2
  · exact exists_788 h0 h1 h2
  · exact exists_789 h0 h1 h2
  · exact exists_790 h0 h1 h2
  · exact exists_791 h0 h1 h2
  · exact exists_792 h0 h1 h2
  · exact exists_793 h0 h1 h2
  · exact exists_794 h0 h1 h2
  · exact exists_795 h0 h1 h2
  · exact exists_796 h0 h1 h2
  · exact exists_797 h0 h1 h2
  · exact exists_798 h0 h1 h2
  · exact exists_799 h0 h1 h2
  · exact exists_800 h0 h1 h2
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_801 h0 h1 h2
  · exact exists_802 h0 h1 h2
  · exact exists_803 h0 h1 h2
  · exact exists_804 h0 h1 h2
  · exact exists_805 h0 h1 h2
  · exact exists_806 h0 h1 h2
  · exact exists_807 h0 h1 h2
  · exact exists_808 h0 h1 h2
  · exact exists_809 h0 h1 h2
  · exact exists_810 h0 h1 h2
  · exact exists_811 h0 h1 h2
  · exact exists_812 h0 h1 h2
  · exact exists_813 h0 h1 h2
  · exact exists_814 h0 h1 h2
  · exact exists_815 h0 h1 h2
  · exact exists_816 h0 h1 h2
  · exact exists_817 h0 h1 h2
  · exact exists_818 h0 h1 h2
  · exact exists_819 h0 h1 h2
  · exact exists_820 h0 h1 h2
  · exact exists_821 h0 h1 h2
  · exact exists_822 h0 h1 h2
  · exact exists_823 h0 h1 h2
  · exact exists_824 h0 h1 h2
  · exact exists_825 h0 h1 h2
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_826 h0 h1 h2
  · exact exists_827 h0 h1 h2
  · exact exists_828 h0 h1 h2
  · exact exists_829 h0 h1 h2
  · exact exists_830 h0 h1 h2
  · exact exists_831 h0 h1 h2
  · exact exists_832 h0 h1 h2
  · exact exists_833 h0 h1 h2
  · exact exists_834 h0 h1 h2
  · exact exists_835 h0 h1 h2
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0 h1 h2
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0 h1 h2
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0 h1 h2
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1 h2
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1 h2
  exact block_876_900 n h876 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 900 < n → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
