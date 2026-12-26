import OMAReductions.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a259940.R1.H2.R1.H2.R1.H2.R1 at a = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a259940

private theorem exists_751 (ha : InA 751) (_h1a : 1 < 751) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 751 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=282001) (n:=564002) (by norm_num) (by norm_num) (by norm_num) : ¬InA 751)
private theorem exists_752 (ha : InA 752) (_h1a : 1 < 752) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 752 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=113101) (n:=565505) (by norm_num) (by norm_num) (by norm_num) : ¬InA 752)
private theorem exists_753 (ha : InA 753) (_h1a : 1 < 753) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 753 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=283505) (n:=567010) (by norm_num) (by norm_num) (by norm_num) : ¬InA 753)
private theorem exists_754 (ha : InA 754) (_h1a : 1 < 754) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 754 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=97) (b:=5861) (n:=568517) (by norm_num) (by norm_num) (by norm_num) : ¬InA 754)
private theorem exists_755 (ha : InA 755) (_h1a : 1 < 755) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 755 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=285013) (n:=570026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 755)
private theorem exists_756 (ha : InA 756) (_h1a : 1 < 756) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 756 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=521) (b:=1097) (n:=571537) (by norm_num) (by norm_num) (by norm_num) : ¬InA 756)
private theorem exists_757 (ha : InA 757) (_h1a : 1 < 757) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 757 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=286525) (n:=573050) (by norm_num) (by norm_num) (by norm_num) : ¬InA 757)
private theorem exists_758 (ha : InA 758) (_h1a : 1 < 758) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 758 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=114913) (n:=574565) (by norm_num) (by norm_num) (by norm_num) : ¬InA 758)
private theorem exists_759 (ha : InA 759) (_h1a : 1 < 759) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 759 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=288041) (n:=576082) (by norm_num) (by norm_num) (by norm_num) : ¬InA 759)
private theorem exists_760 (ha : InA 760) (_h1a : 1 < 760) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 760 = b + c :=
  ⟨10, 750, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_761 (ha : InA 761) (_h1a : 1 < 761) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 761 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=289561) (n:=579122) (by norm_num) (by norm_num) (by norm_num) : ¬InA 761)
private theorem exists_762 (ha : InA 762) (_h1a : 1 < 762) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 762 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=116129) (n:=580645) (by norm_num) (by norm_num) (by norm_num) : ¬InA 762)
private theorem exists_763 (ha : InA 763) (_h1a : 1 < 763) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 763 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=291085) (n:=582170) (by norm_num) (by norm_num) (by norm_num) : ¬InA 763)
private theorem exists_764 (ha : InA 764) (_h1a : 1 < 764) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 764 = b + c :=
  ⟨4, 760, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_765 (ha : InA 765) (_h1a : 1 < 765) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 765 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=292613) (n:=585226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 765)
private theorem exists_766 (ha : InA 766) (_h1a : 1 < 766) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 766 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=20233) (n:=586757) (by norm_num) (by norm_num) (by norm_num) : ¬InA 766)
private theorem exists_767 (ha : InA 767) (_h1a : 1 < 767) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 767 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=294145) (n:=588290) (by norm_num) (by norm_num) (by norm_num) : ¬InA 767)
private theorem exists_768 (ha : InA 768) (_h1a : 1 < 768) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 768 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=117965) (n:=589825) (by norm_num) (by norm_num) (by norm_num) : ¬InA 768)
private theorem exists_769 (ha : InA 769) (_h1a : 1 < 769) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 769 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=295681) (n:=591362) (by norm_num) (by norm_num) (by norm_num) : ¬InA 769)
private theorem exists_770 (ha : InA 770) (_h1a : 1 < 770) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 770 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=41) (b:=14461) (n:=592901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 770)
private theorem exists_771 (ha : InA 771) (_h1a : 1 < 771) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 771 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=297221) (n:=594442) (by norm_num) (by norm_num) (by norm_num) : ¬InA 771)
private theorem exists_772 (ha : InA 772) (_h1a : 1 < 772) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 772 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=119197) (n:=595985) (by norm_num) (by norm_num) (by norm_num) : ¬InA 772)
private theorem exists_773 (ha : InA 773) (_h1a : 1 < 773) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 773 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=298765) (n:=597530) (by norm_num) (by norm_num) (by norm_num) : ¬InA 773)
private theorem exists_774 (ha : InA 774) (_h1a : 1 < 774) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 774 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=197) (b:=3041) (n:=599077) (by norm_num) (by norm_num) (by norm_num) : ¬InA 774)
private theorem exists_775 (ha : InA 775) (_h1a : 1 < 775) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 775 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=300313) (n:=600626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 775)
private theorem exists_776 (ha : InA 776) (_h1a : 1 < 776) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 776 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=73) (b:=8249) (n:=602177) (by norm_num) (by norm_num) (by norm_num) : ¬InA 776)
private theorem exists_777 (ha : InA 777) (_h1a : 1 < 777) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 777 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=301865) (n:=603730) (by norm_num) (by norm_num) (by norm_num) : ¬InA 777)
private theorem exists_778 (ha : InA 778) (_h1a : 1 < 778) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 778 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=121057) (n:=605285) (by norm_num) (by norm_num) (by norm_num) : ¬InA 778)
private theorem exists_779 (ha : InA 779) (_h1a : 1 < 779) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 779 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=303421) (n:=606842) (by norm_num) (by norm_num) (by norm_num) : ¬InA 779)
private theorem exists_780 (ha : InA 780) (_h1a : 1 < 780) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 780 = b + c :=
  ⟨16, 764, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_781 (ha : InA 781) (_h1a : 1 < 781) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 781 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=304981) (n:=609962) (by norm_num) (by norm_num) (by norm_num) : ¬InA 781)
private theorem exists_782 (ha : InA 782) (_h1a : 1 < 782) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 782 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=122305) (n:=611525) (by norm_num) (by norm_num) (by norm_num) : ¬InA 782)
private theorem exists_783 (ha : InA 783) (_h1a : 1 < 783) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 783 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=306545) (n:=613090) (by norm_num) (by norm_num) (by norm_num) : ¬InA 783)
private theorem exists_784 (ha : InA 784) (_h1a : 1 < 784) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 784 = b + c :=
  ⟨4, 780, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_785 (ha : InA 785) (_h1a : 1 < 785) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 785 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=308113) (n:=616226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 785)
private theorem exists_786 (ha : InA 786) (_h1a : 1 < 786) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 786 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=36341) (n:=617797) (by norm_num) (by norm_num) (by norm_num) : ¬InA 786)
private theorem exists_787 (ha : InA 787) (_h1a : 1 < 787) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 787 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=309685) (n:=619370) (by norm_num) (by norm_num) (by norm_num) : ¬InA 787)
private theorem exists_788 (ha : InA 788) (_h1a : 1 < 788) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 788 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=124189) (n:=620945) (by norm_num) (by norm_num) (by norm_num) : ¬InA 788)
private theorem exists_789 (ha : InA 789) (_h1a : 1 < 789) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 789 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=311261) (n:=622522) (by norm_num) (by norm_num) (by norm_num) : ¬InA 789)
private theorem exists_790 (ha : InA 790) (_h1a : 1 < 790) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 790 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=281) (b:=2221) (n:=624101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 790)
private theorem exists_791 (ha : InA 791) (_h1a : 1 < 791) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 791 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=312841) (n:=625682) (by norm_num) (by norm_num) (by norm_num) : ¬InA 791)
private theorem exists_792 (ha : InA 792) (_h1a : 1 < 792) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 792 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=125453) (n:=627265) (by norm_num) (by norm_num) (by norm_num) : ¬InA 792)
private theorem exists_793 (ha : InA 793) (_h1a : 1 < 793) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 793 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=314425) (n:=628850) (by norm_num) (by norm_num) (by norm_num) : ¬InA 793)
private theorem exists_794 (ha : InA 794) (_h1a : 1 < 794) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 794 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=229) (b:=2753) (n:=630437) (by norm_num) (by norm_num) (by norm_num) : ¬InA 794)
private theorem exists_795 (ha : InA 795) (_h1a : 1 < 795) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 795 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=316013) (n:=632026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 795)
private theorem exists_796 (ha : InA 796) (_h1a : 1 < 796) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 796 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=109) (b:=5813) (n:=633617) (by norm_num) (by norm_num) (by norm_num) : ¬InA 796)
private theorem exists_797 (ha : InA 797) (_h1a : 1 < 797) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 797 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=317605) (n:=635210) (by norm_num) (by norm_num) (by norm_num) : ¬InA 797)
private theorem exists_798 (ha : InA 798) (_h1a : 1 < 798) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 798 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=127361) (n:=636805) (by norm_num) (by norm_num) (by norm_num) : ¬InA 798)
private theorem exists_799 (ha : InA 799) (_h1a : 1 < 799) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 799 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=319201) (n:=638402) (by norm_num) (by norm_num) (by norm_num) : ¬InA 799)
private theorem exists_800 (ha : InA 800) (_h1a : 1 < 800) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 800 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=22069) (n:=640001) (by norm_num) (by norm_num) (by norm_num) : ¬InA 800)
private theorem exists_801 (ha : InA 801) (_h1a : 1 < 801) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 801 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=320801) (n:=641602) (by norm_num) (by norm_num) (by norm_num) : ¬InA 801)
private theorem exists_802 (ha : InA 802) (_h1a : 1 < 802) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 802 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=128641) (n:=643205) (by norm_num) (by norm_num) (by norm_num) : ¬InA 802)
private theorem exists_803 (ha : InA 803) (_h1a : 1 < 803) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 803 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=322405) (n:=644810) (by norm_num) (by norm_num) (by norm_num) : ¬InA 803)
private theorem exists_804 (ha : InA 804) (_h1a : 1 < 804) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 804 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=61) (b:=10597) (n:=646417) (by norm_num) (by norm_num) (by norm_num) : ¬InA 804)
private theorem exists_805 (ha : InA 805) (_h1a : 1 < 805) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 805 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=324013) (n:=648026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 805)
private theorem exists_806 (ha : InA 806) (_h1a : 1 < 806) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 806 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=113) (b:=5749) (n:=649637) (by norm_num) (by norm_num) (by norm_num) : ¬InA 806)
private theorem exists_807 (ha : InA 807) (_h1a : 1 < 807) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 807 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=325625) (n:=651250) (by norm_num) (by norm_num) (by norm_num) : ¬InA 807)
private theorem exists_808 (ha : InA 808) (_h1a : 1 < 808) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 808 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=130573) (n:=652865) (by norm_num) (by norm_num) (by norm_num) : ¬InA 808)
private theorem exists_809 (ha : InA 809) (_h1a : 1 < 809) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 809 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=327241) (n:=654482) (by norm_num) (by norm_num) (by norm_num) : ¬InA 809)
private theorem exists_810 (ha : InA 810) (_h1a : 1 < 810) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 810 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=509) (b:=1289) (n:=656101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 810)
private theorem exists_811 (ha : InA 811) (_h1a : 1 < 811) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 811 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=328861) (n:=657722) (by norm_num) (by norm_num) (by norm_num) : ¬InA 811)
private theorem exists_812 (ha : InA 812) (_h1a : 1 < 812) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 812 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=131869) (n:=659345) (by norm_num) (by norm_num) (by norm_num) : ¬InA 812)
private theorem exists_813 (ha : InA 813) (_h1a : 1 < 813) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 813 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=330485) (n:=660970) (by norm_num) (by norm_num) (by norm_num) : ¬InA 813)
private theorem exists_814 (ha : InA 814) (_h1a : 1 < 814) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 814 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=50969) (n:=662597) (by norm_num) (by norm_num) (by norm_num) : ¬InA 814)
private theorem exists_815 (ha : InA 815) (_h1a : 1 < 815) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 815 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=332113) (n:=664226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 815)
private theorem exists_816 (ha : InA 816) (_h1a : 1 < 816) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 816 = b + c :=
  ⟨36, 780, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_817 (ha : InA 817) (_h1a : 1 < 817) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 817 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=333745) (n:=667490) (by norm_num) (by norm_num) (by norm_num) : ¬InA 817)
private theorem exists_818 (ha : InA 818) (_h1a : 1 < 818) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 818 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=133825) (n:=669125) (by norm_num) (by norm_num) (by norm_num) : ¬InA 818)
private theorem exists_819 (ha : InA 819) (_h1a : 1 < 819) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 819 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=335381) (n:=670762) (by norm_num) (by norm_num) (by norm_num) : ¬InA 819)
private theorem exists_820 (ha : InA 820) (_h1a : 1 < 820) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 820 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=39553) (n:=672401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 820)
private theorem exists_821 (ha : InA 821) (_h1a : 1 < 821) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 821 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=337021) (n:=674042) (by norm_num) (by norm_num) (by norm_num) : ¬InA 821)
private theorem exists_822 (ha : InA 822) (_h1a : 1 < 822) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 822 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=135137) (n:=675685) (by norm_num) (by norm_num) (by norm_num) : ¬InA 822)
private theorem exists_823 (ha : InA 823) (_h1a : 1 < 823) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 823 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=338665) (n:=677330) (by norm_num) (by norm_num) (by norm_num) : ¬InA 823)
private theorem exists_824 (ha : InA 824) (_h1a : 1 < 824) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 824 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=52229) (n:=678977) (by norm_num) (by norm_num) (by norm_num) : ¬InA 824)
private theorem exists_825 (ha : InA 825) (_h1a : 1 < 825) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 825 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=340313) (n:=680626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 825)
private theorem exists_826 (ha : InA 826) (_h1a : 1 < 826) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 826 = b + c :=
  ⟨10, 816, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_827 (ha : InA 827) (_h1a : 1 < 827) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 827 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=341965) (n:=683930) (by norm_num) (by norm_num) (by norm_num) : ¬InA 827)
private theorem exists_828 (ha : InA 828) (_h1a : 1 < 828) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 828 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=137117) (n:=685585) (by norm_num) (by norm_num) (by norm_num) : ¬InA 828)
private theorem exists_829 (ha : InA 829) (_h1a : 1 < 829) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 829 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=343621) (n:=687242) (by norm_num) (by norm_num) (by norm_num) : ¬InA 829)
private theorem exists_830 (ha : InA 830) (_h1a : 1 < 830) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 830 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=73) (b:=9437) (n:=688901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 830)
private theorem exists_831 (ha : InA 831) (_h1a : 1 < 831) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 831 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=345281) (n:=690562) (by norm_num) (by norm_num) (by norm_num) : ¬InA 831)
private theorem exists_832 (ha : InA 832) (_h1a : 1 < 832) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 832 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=138445) (n:=692225) (by norm_num) (by norm_num) (by norm_num) : ¬InA 832)
private theorem exists_833 (ha : InA 833) (_h1a : 1 < 833) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 833 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=346945) (n:=693890) (by norm_num) (by norm_num) (by norm_num) : ¬InA 833)
private theorem exists_834 (ha : InA 834) (_h1a : 1 < 834) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 834 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=349) (b:=1993) (n:=695557) (by norm_num) (by norm_num) (by norm_num) : ¬InA 834)
private theorem exists_835 (ha : InA 835) (_h1a : 1 < 835) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 835 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=348613) (n:=697226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 835)
private theorem exists_836 (ha : InA 836) (_h1a : 1 < 836) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 836 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=701) (b:=997) (n:=698897) (by norm_num) (by norm_num) (by norm_num) : ¬InA 836)
private theorem exists_837 (ha : InA 837) (_h1a : 1 < 837) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 837 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=350285) (n:=700570) (by norm_num) (by norm_num) (by norm_num) : ¬InA 837)
private theorem exists_838 (ha : InA 838) (_h1a : 1 < 838) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 838 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=140449) (n:=702245) (by norm_num) (by norm_num) (by norm_num) : ¬InA 838)
private theorem exists_839 (ha : InA 839) (_h1a : 1 < 839) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 839 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=351961) (n:=703922) (by norm_num) (by norm_num) (by norm_num) : ¬InA 839)
private theorem exists_840 (ha : InA 840) (_h1a : 1 < 840) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 840 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=54277) (n:=705601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 840)
private theorem exists_841 (ha : InA 841) (_h1a : 1 < 841) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 841 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=353641) (n:=707282) (by norm_num) (by norm_num) (by norm_num) : ¬InA 841)
private theorem exists_842 (ha : InA 842) (_h1a : 1 < 842) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 842 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=141793) (n:=708965) (by norm_num) (by norm_num) (by norm_num) : ¬InA 842)
private theorem exists_843 (ha : InA 843) (_h1a : 1 < 843) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 843 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=355325) (n:=710650) (by norm_num) (by norm_num) (by norm_num) : ¬InA 843)
private theorem exists_844 (ha : InA 844) (_h1a : 1 < 844) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 844 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=757) (b:=941) (n:=712337) (by norm_num) (by norm_num) (by norm_num) : ¬InA 844)
private theorem exists_845 (ha : InA 845) (_h1a : 1 < 845) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 845 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=357013) (n:=714026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 845)
private theorem exists_846 (ha : InA 846) (_h1a : 1 < 846) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 846 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=42101) (n:=715717) (by norm_num) (by norm_num) (by norm_num) : ¬InA 846)
private theorem exists_847 (ha : InA 847) (_h1a : 1 < 847) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 847 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=358705) (n:=717410) (by norm_num) (by norm_num) (by norm_num) : ¬InA 847)
private theorem exists_848 (ha : InA 848) (_h1a : 1 < 848) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 848 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=143821) (n:=719105) (by norm_num) (by norm_num) (by norm_num) : ¬InA 848)
private theorem exists_849 (ha : InA 849) (_h1a : 1 < 849) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 849 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=360401) (n:=720802) (by norm_num) (by norm_num) (by norm_num) : ¬InA 849)
private theorem exists_850 (ha : InA 850) (_h1a : 1 < 850) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 850 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=55577) (n:=722501) (by norm_num) (by norm_num) (by norm_num) : ¬InA 850)
private theorem exists_851 (ha : InA 851) (_h1a : 1 < 851) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 851 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=362101) (n:=724202) (by norm_num) (by norm_num) (by norm_num) : ¬InA 851)
private theorem exists_852 (ha : InA 852) (_h1a : 1 < 852) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 852 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=145181) (n:=725905) (by norm_num) (by norm_num) (by norm_num) : ¬InA 852)
private theorem exists_853 (ha : InA 853) (_h1a : 1 < 853) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 853 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=363805) (n:=727610) (by norm_num) (by norm_num) (by norm_num) : ¬InA 853)
private theorem exists_854 (ha : InA 854) (_h1a : 1 < 854) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 854 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=42901) (n:=729317) (by norm_num) (by norm_num) (by norm_num) : ¬InA 854)
private theorem exists_855 (ha : InA 855) (_h1a : 1 < 855) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 855 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=365513) (n:=731026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 855)
private theorem exists_856 (ha : InA 856) (_h1a : 1 < 856) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 856 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=89) (b:=8233) (n:=732737) (by norm_num) (by norm_num) (by norm_num) : ¬InA 856)
private theorem exists_857 (ha : InA 857) (_h1a : 1 < 857) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 857 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=367225) (n:=734450) (by norm_num) (by norm_num) (by norm_num) : ¬InA 857)
private theorem exists_858 (ha : InA 858) (_h1a : 1 < 858) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 858 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=147233) (n:=736165) (by norm_num) (by norm_num) (by norm_num) : ¬InA 858)
private theorem exists_859 (ha : InA 859) (_h1a : 1 < 859) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 859 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=368941) (n:=737882) (by norm_num) (by norm_num) (by norm_num) : ¬InA 859)
private theorem exists_860 (ha : InA 860) (_h1a : 1 < 860) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 860 = b + c :=
  ⟨110, 750, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_861 (ha : InA 861) (_h1a : 1 < 861) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 861 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=370661) (n:=741322) (by norm_num) (by norm_num) (by norm_num) : ¬InA 861)
private theorem exists_862 (ha : InA 862) (_h1a : 1 < 862) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 862 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=148609) (n:=743045) (by norm_num) (by norm_num) (by norm_num) : ¬InA 862)
private theorem exists_863 (ha : InA 863) (_h1a : 1 < 863) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 863 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=372385) (n:=744770) (by norm_num) (by norm_num) (by norm_num) : ¬InA 863)
private theorem exists_864 (ha : InA 864) (_h1a : 1 < 864) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 864 = b + c :=
  ⟨4, 860, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_865 (ha : InA 865) (_h1a : 1 < 865) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 865 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=374113) (n:=748226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 865)
private theorem exists_866 (ha : InA 866) (_h1a : 1 < 866) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 866 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=57689) (n:=749957) (by norm_num) (by norm_num) (by norm_num) : ¬InA 866)
private theorem exists_867 (ha : InA 867) (_h1a : 1 < 867) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 867 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=375845) (n:=751690) (by norm_num) (by norm_num) (by norm_num) : ¬InA 867)
private theorem exists_868 (ha : InA 868) (_h1a : 1 < 868) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 868 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=150685) (n:=753425) (by norm_num) (by norm_num) (by norm_num) : ¬InA 868)
private theorem exists_869 (ha : InA 869) (_h1a : 1 < 869) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 869 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=377581) (n:=755162) (by norm_num) (by norm_num) (by norm_num) : ¬InA 869)
private theorem exists_870 (ha : InA 870) (_h1a : 1 < 870) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 870 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=41) (b:=18461) (n:=756901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 870)
private theorem exists_871 (ha : InA 871) (_h1a : 1 < 871) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 871 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=379321) (n:=758642) (by norm_num) (by norm_num) (by norm_num) : ¬InA 871)
private theorem exists_872 (ha : InA 872) (_h1a : 1 < 872) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 872 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=152077) (n:=760385) (by norm_num) (by norm_num) (by norm_num) : ¬InA 872)
private theorem exists_873 (ha : InA 873) (_h1a : 1 < 873) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 873 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=381065) (n:=762130) (by norm_num) (by norm_num) (by norm_num) : ¬InA 873)
private theorem exists_874 (ha : InA 874) (_h1a : 1 < 874) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 874 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=461) (b:=1657) (n:=763877) (by norm_num) (by norm_num) (by norm_num) : ¬InA 874)
private theorem exists_875 (ha : InA 875) (_h1a : 1 < 875) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 875 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=382813) (n:=765626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 875)
private theorem exists_876 (ha : InA 876) (_h1a : 1 < 876) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 876 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=59029) (n:=767377) (by norm_num) (by norm_num) (by norm_num) : ¬InA 876)
private theorem exists_877 (ha : InA 877) (_h1a : 1 < 877) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 877 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=384565) (n:=769130) (by norm_num) (by norm_num) (by norm_num) : ¬InA 877)
private theorem exists_878 (ha : InA 878) (_h1a : 1 < 878) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 878 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=154177) (n:=770885) (by norm_num) (by norm_num) (by norm_num) : ¬InA 878)
private theorem exists_879 (ha : InA 879) (_h1a : 1 < 879) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 879 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=386321) (n:=772642) (by norm_num) (by norm_num) (by norm_num) : ¬InA 879)
private theorem exists_880 (ha : InA 880) (_h1a : 1 < 880) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 880 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=45553) (n:=774401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 880)
private theorem exists_881 (ha : InA 881) (_h1a : 1 < 881) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 881 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=388081) (n:=776162) (by norm_num) (by norm_num) (by norm_num) : ¬InA 881)
private theorem exists_882 (ha : InA 882) (_h1a : 1 < 882) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 882 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=155585) (n:=777925) (by norm_num) (by norm_num) (by norm_num) : ¬InA 882)
private theorem exists_883 (ha : InA 883) (_h1a : 1 < 883) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 883 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=389845) (n:=779690) (by norm_num) (by norm_num) (by norm_num) : ¬InA 883)
private theorem exists_884 (ha : InA 884) (_h1a : 1 < 884) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 884 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=193) (b:=4049) (n:=781457) (by norm_num) (by norm_num) (by norm_num) : ¬InA 884)
private theorem exists_885 (ha : InA 885) (_h1a : 1 < 885) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 885 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=391613) (n:=783226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 885)
private theorem exists_886 (ha : InA 886) (_h1a : 1 < 886) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 886 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=181) (b:=4337) (n:=784997) (by norm_num) (by norm_num) (by norm_num) : ¬InA 886)
private theorem exists_887 (ha : InA 887) (_h1a : 1 < 887) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 887 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=393385) (n:=786770) (by norm_num) (by norm_num) (by norm_num) : ¬InA 887)
private theorem exists_888 (ha : InA 888) (_h1a : 1 < 888) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 888 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=157709) (n:=788545) (by norm_num) (by norm_num) (by norm_num) : ¬InA 888)
private theorem exists_889 (ha : InA 889) (_h1a : 1 < 889) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 889 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=395161) (n:=790322) (by norm_num) (by norm_num) (by norm_num) : ¬InA 889)
private theorem exists_890 (ha : InA 890) (_h1a : 1 < 890) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 890 = b + c :=
  ⟨26, 864, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_891 (ha : InA 891) (_h1a : 1 < 891) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 891 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=396941) (n:=793882) (by norm_num) (by norm_num) (by norm_num) : ¬InA 891)
private theorem exists_892 (ha : InA 892) (_h1a : 1 < 892) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 892 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=159133) (n:=795665) (by norm_num) (by norm_num) (by norm_num) : ¬InA 892)
private theorem exists_893 (ha : InA 893) (_h1a : 1 < 893) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 893 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=398725) (n:=797450) (by norm_num) (by norm_num) (by norm_num) : ¬InA 893)
private theorem exists_894 (ha : InA 894) (_h1a : 1 < 894) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 894 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=37) (b:=21601) (n:=799237) (by norm_num) (by norm_num) (by norm_num) : ¬InA 894)
private theorem exists_895 (ha : InA 895) (_h1a : 1 < 895) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 895 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=400513) (n:=801026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 895)
private theorem exists_896 (ha : InA 896) (_h1a : 1 < 896) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 896 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=281) (b:=2857) (n:=802817) (by norm_num) (by norm_num) (by norm_num) : ¬InA 896)
private theorem exists_897 (ha : InA 897) (_h1a : 1 < 897) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 897 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=402305) (n:=804610) (by norm_num) (by norm_num) (by norm_num) : ¬InA 897)
private theorem exists_898 (ha : InA 898) (_h1a : 1 < 898) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 898 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=161281) (n:=806405) (by norm_num) (by norm_num) (by norm_num) : ¬InA 898)
private theorem exists_899 (ha : InA 899) (_h1a : 1 < 899) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 899 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=404101) (n:=808202) (by norm_num) (by norm_num) (by norm_num) : ¬InA 899)
private theorem exists_900 (ha : InA 900) (_h1a : 1 < 900) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 900 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=241) (b:=3361) (n:=810001) (by norm_num) (by norm_num) (by norm_num) : ¬InA 900)

private theorem block_751_775 (a : ℕ) (hlo : 751 ≤ a) (hhi : a ≤ 775) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_776_800 (a : ℕ) (hlo : 776 ≤ a) (hhi : a ≤ 800) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_801_825 (a : ℕ) (hlo : 801 ≤ a) (hhi : a ≤ 825) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_826_850 (a : ℕ) (hlo : 826 ≤ a) (hhi : a ≤ 850) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_851_875 (a : ℕ) (hlo : 851 ≤ a) (hhi : a ≤ 875) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_876_900 (a : ℕ) (hlo : 876 ≤ a) (hhi : a ≤ 900) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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

private theorem of_range (a : ℕ) (hlo : 751 ≤ a) (hN : a ≤ 900) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  rcases Nat.lt_or_ge a 776 with h776 | h776
  · exact block_751_775 a hlo (Nat.lt_succ_iff.mp h776) h0 h1
  rcases Nat.lt_or_ge a 801 with h801 | h801
  · exact block_776_800 a h776 (Nat.lt_succ_iff.mp h801) h0 h1
  rcases Nat.lt_or_ge a 826 with h826 | h826
  · exact block_801_825 a h801 (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge a 851 with h851 | h851
  · exact block_826_850 a h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge a 876 with h876 | h876
  · exact block_851_875 a h851 (Nat.lt_succ_iff.mp h876) h0 h1
  exact block_876_900 a h876 hN h0 h1

def H1 : Prop := ∀ a : ℕ, 750 < a → a ≤ 900 → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

def H2 : Prop := ∀ a : ℕ, 900 < a → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

theorem H1_holds : H1 := by
  intro a hlo hhi h0 h1
  have hl : 751 ≤ a := by omega
  exact of_range a hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a hlo a0 a1
  by_cases hle : a ≤ 900
  · exact h1 a hlo hle a0 a1
  · exact h2 a (by omega) a0 a1

end OMA.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1_H2_R1
