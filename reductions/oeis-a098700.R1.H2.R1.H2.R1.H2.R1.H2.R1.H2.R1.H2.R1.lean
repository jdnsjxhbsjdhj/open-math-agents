import OMAReductions.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a098700.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 912 (cases in [763, 912]). -/

namespace OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a098700
private lemma ad_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : arithDeriv (p*q) = p + q := by
  have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Finset.sum_union (by simpa [Finset.disjoint_singleton] using hne), Finset.sum_singleton, Finset.sum_singleton, Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, hne, hne.symm, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  omega

private lemma ad_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p*p) = 2*p := by
  have hpq : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hp.ne_zero, hp.primeFactors]
  simp [Nat.factorization_mul hp.ne_zero hp.ne_zero, hp.factorization, Nat.mul_div_cancel _ hp.pos]

private theorem exists_763 (he : Even 763) :
    ∃ x : ℕ, arithDeriv x = 763 :=
  absurd he (by decide)
private theorem exists_764 (he : Even 764) :
    ∃ x : ℕ, arithDeriv x = 764 :=
  ⟨2283, by rw [show (2283:ℕ) = 3*761 by norm_num, ad_semiprime (p := 3) (q := 761) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_765 (he : Even 765) :
    ∃ x : ℕ, arithDeriv x = 765 :=
  absurd he (by decide)
private theorem exists_766 (he : Even 766) :
    ∃ x : ℕ, arithDeriv x = 766 :=
  ⟨3805, by rw [show (3805:ℕ) = 5*761 by norm_num, ad_semiprime (p := 5) (q := 761) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_767 (he : Even 767) :
    ∃ x : ℕ, arithDeriv x = 767 :=
  absurd he (by decide)
private theorem exists_768 (he : Even 768) :
    ∃ x : ℕ, arithDeriv x = 768 :=
  ⟨5327, by rw [show (5327:ℕ) = 7*761 by norm_num, ad_semiprime (p := 7) (q := 761) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_769 (he : Even 769) :
    ∃ x : ℕ, arithDeriv x = 769 :=
  absurd he (by decide)
private theorem exists_770 (he : Even 770) :
    ∃ x : ℕ, arithDeriv x = 770 :=
  ⟨9841, by rw [show (9841:ℕ) = 13*757 by norm_num, ad_semiprime (p := 13) (q := 757) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_771 (he : Even 771) :
    ∃ x : ℕ, arithDeriv x = 771 :=
  absurd he (by decide)
private theorem exists_772 (he : Even 772) :
    ∃ x : ℕ, arithDeriv x = 772 :=
  ⟨2307, by rw [show (2307:ℕ) = 3*769 by norm_num, ad_semiprime (p := 3) (q := 769) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_773 (he : Even 773) :
    ∃ x : ℕ, arithDeriv x = 773 :=
  absurd he (by decide)
private theorem exists_774 (he : Even 774) :
    ∃ x : ℕ, arithDeriv x = 774 :=
  ⟨3845, by rw [show (3845:ℕ) = 5*769 by norm_num, ad_semiprime (p := 5) (q := 769) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_775 (he : Even 775) :
    ∃ x : ℕ, arithDeriv x = 775 :=
  absurd he (by decide)
private theorem exists_776 (he : Even 776) :
    ∃ x : ℕ, arithDeriv x = 776 :=
  ⟨2319, by rw [show (2319:ℕ) = 3*773 by norm_num, ad_semiprime (p := 3) (q := 773) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_777 (he : Even 777) :
    ∃ x : ℕ, arithDeriv x = 777 :=
  absurd he (by decide)
private theorem exists_778 (he : Even 778) :
    ∃ x : ℕ, arithDeriv x = 778 :=
  ⟨3865, by rw [show (3865:ℕ) = 5*773 by norm_num, ad_semiprime (p := 5) (q := 773) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_779 (he : Even 779) :
    ∃ x : ℕ, arithDeriv x = 779 :=
  absurd he (by decide)
private theorem exists_780 (he : Even 780) :
    ∃ x : ℕ, arithDeriv x = 780 :=
  ⟨5411, by rw [show (5411:ℕ) = 7*773 by norm_num, ad_semiprime (p := 7) (q := 773) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_781 (he : Even 781) :
    ∃ x : ℕ, arithDeriv x = 781 :=
  absurd he (by decide)
private theorem exists_782 (he : Even 782) :
    ∃ x : ℕ, arithDeriv x = 782 :=
  ⟨9997, by rw [show (9997:ℕ) = 13*769 by norm_num, ad_semiprime (p := 13) (q := 769) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_783 (he : Even 783) :
    ∃ x : ℕ, arithDeriv x = 783 :=
  absurd he (by decide)
private theorem exists_784 (he : Even 784) :
    ∃ x : ℕ, arithDeriv x = 784 :=
  ⟨8503, by rw [show (8503:ℕ) = 11*773 by norm_num, ad_semiprime (p := 11) (q := 773) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_785 (he : Even 785) :
    ∃ x : ℕ, arithDeriv x = 785 :=
  absurd he (by decide)
private theorem exists_786 (he : Even 786) :
    ∃ x : ℕ, arithDeriv x = 786 :=
  ⟨10049, by rw [show (10049:ℕ) = 13*773 by norm_num, ad_semiprime (p := 13) (q := 773) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_787 (he : Even 787) :
    ∃ x : ℕ, arithDeriv x = 787 :=
  absurd he (by decide)
private theorem exists_788 (he : Even 788) :
    ∃ x : ℕ, arithDeriv x = 788 :=
  ⟨14611, by rw [show (14611:ℕ) = 19*769 by norm_num, ad_semiprime (p := 19) (q := 769) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_789 (he : Even 789) :
    ∃ x : ℕ, arithDeriv x = 789 :=
  absurd he (by decide)
private theorem exists_790 (he : Even 790) :
    ∃ x : ℕ, arithDeriv x = 790 :=
  ⟨2361, by rw [show (2361:ℕ) = 3*787 by norm_num, ad_semiprime (p := 3) (q := 787) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_791 (he : Even 791) :
    ∃ x : ℕ, arithDeriv x = 791 :=
  absurd he (by decide)
private theorem exists_792 (he : Even 792) :
    ∃ x : ℕ, arithDeriv x = 792 :=
  ⟨3935, by rw [show (3935:ℕ) = 5*787 by norm_num, ad_semiprime (p := 5) (q := 787) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_793 (he : Even 793) :
    ∃ x : ℕ, arithDeriv x = 793 :=
  absurd he (by decide)
private theorem exists_794 (he : Even 794) :
    ∃ x : ℕ, arithDeriv x = 794 :=
  ⟨5509, by rw [show (5509:ℕ) = 7*787 by norm_num, ad_semiprime (p := 7) (q := 787) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_795 (he : Even 795) :
    ∃ x : ℕ, arithDeriv x = 795 :=
  absurd he (by decide)
private theorem exists_796 (he : Even 796) :
    ∃ x : ℕ, arithDeriv x = 796 :=
  ⟨17779, by rw [show (17779:ℕ) = 23*773 by norm_num, ad_semiprime (p := 23) (q := 773) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_797 (he : Even 797) :
    ∃ x : ℕ, arithDeriv x = 797 :=
  absurd he (by decide)
private theorem exists_798 (he : Even 798) :
    ∃ x : ℕ, arithDeriv x = 798 :=
  ⟨8657, by rw [show (8657:ℕ) = 11*787 by norm_num, ad_semiprime (p := 11) (q := 787) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_799 (he : Even 799) :
    ∃ x : ℕ, arithDeriv x = 799 :=
  absurd he (by decide)
private theorem exists_800 (he : Even 800) :
    ∃ x : ℕ, arithDeriv x = 800 :=
  ⟨2391, by rw [show (2391:ℕ) = 3*797 by norm_num, ad_semiprime (p := 3) (q := 797) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_801 (he : Even 801) :
    ∃ x : ℕ, arithDeriv x = 801 :=
  absurd he (by decide)
private theorem exists_802 (he : Even 802) :
    ∃ x : ℕ, arithDeriv x = 802 :=
  ⟨3985, by rw [show (3985:ℕ) = 5*797 by norm_num, ad_semiprime (p := 5) (q := 797) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_803 (he : Even 803) :
    ∃ x : ℕ, arithDeriv x = 803 :=
  absurd he (by decide)
private theorem exists_804 (he : Even 804) :
    ∃ x : ℕ, arithDeriv x = 804 :=
  ⟨5579, by rw [show (5579:ℕ) = 7*797 by norm_num, ad_semiprime (p := 7) (q := 797) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_805 (he : Even 805) :
    ∃ x : ℕ, arithDeriv x = 805 :=
  absurd he (by decide)
private theorem exists_806 (he : Even 806) :
    ∃ x : ℕ, arithDeriv x = 806 :=
  ⟨14953, by rw [show (14953:ℕ) = 19*787 by norm_num, ad_semiprime (p := 19) (q := 787) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_807 (he : Even 807) :
    ∃ x : ℕ, arithDeriv x = 807 :=
  absurd he (by decide)
private theorem exists_808 (he : Even 808) :
    ∃ x : ℕ, arithDeriv x = 808 :=
  ⟨8767, by rw [show (8767:ℕ) = 11*797 by norm_num, ad_semiprime (p := 11) (q := 797) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_809 (he : Even 809) :
    ∃ x : ℕ, arithDeriv x = 809 :=
  absurd he (by decide)
private theorem exists_810 (he : Even 810) :
    ∃ x : ℕ, arithDeriv x = 810 :=
  ⟨10361, by rw [show (10361:ℕ) = 13*797 by norm_num, ad_semiprime (p := 13) (q := 797) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_811 (he : Even 811) :
    ∃ x : ℕ, arithDeriv x = 811 :=
  absurd he (by decide)
private theorem exists_812 (he : Even 812) :
    ∃ x : ℕ, arithDeriv x = 812 :=
  ⟨2427, by rw [show (2427:ℕ) = 3*809 by norm_num, ad_semiprime (p := 3) (q := 809) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_813 (he : Even 813) :
    ∃ x : ℕ, arithDeriv x = 813 :=
  absurd he (by decide)
private theorem exists_814 (he : Even 814) :
    ∃ x : ℕ, arithDeriv x = 814 :=
  ⟨2433, by rw [show (2433:ℕ) = 3*811 by norm_num, ad_semiprime (p := 3) (q := 811) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_815 (he : Even 815) :
    ∃ x : ℕ, arithDeriv x = 815 :=
  absurd he (by decide)
private theorem exists_816 (he : Even 816) :
    ∃ x : ℕ, arithDeriv x = 816 :=
  ⟨4055, by rw [show (4055:ℕ) = 5*811 by norm_num, ad_semiprime (p := 5) (q := 811) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_817 (he : Even 817) :
    ∃ x : ℕ, arithDeriv x = 817 :=
  absurd he (by decide)
private theorem exists_818 (he : Even 818) :
    ∃ x : ℕ, arithDeriv x = 818 :=
  ⟨5677, by rw [show (5677:ℕ) = 7*811 by norm_num, ad_semiprime (p := 7) (q := 811) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_819 (he : Even 819) :
    ∃ x : ℕ, arithDeriv x = 819 :=
  absurd he (by decide)
private theorem exists_820 (he : Even 820) :
    ∃ x : ℕ, arithDeriv x = 820 :=
  ⟨8899, by rw [show (8899:ℕ) = 11*809 by norm_num, ad_semiprime (p := 11) (q := 809) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_821 (he : Even 821) :
    ∃ x : ℕ, arithDeriv x = 821 :=
  absurd he (by decide)
private theorem exists_822 (he : Even 822) :
    ∃ x : ℕ, arithDeriv x = 822 :=
  ⟨8921, by rw [show (8921:ℕ) = 11*811 by norm_num, ad_semiprime (p := 11) (q := 811) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_823 (he : Even 823) :
    ∃ x : ℕ, arithDeriv x = 823 :=
  absurd he (by decide)
private theorem exists_824 (he : Even 824) :
    ∃ x : ℕ, arithDeriv x = 824 :=
  ⟨2463, by rw [show (2463:ℕ) = 3*821 by norm_num, ad_semiprime (p := 3) (q := 821) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_825 (he : Even 825) :
    ∃ x : ℕ, arithDeriv x = 825 :=
  absurd he (by decide)
private theorem exists_826 (he : Even 826) :
    ∃ x : ℕ, arithDeriv x = 826 :=
  ⟨2469, by rw [show (2469:ℕ) = 3*823 by norm_num, ad_semiprime (p := 3) (q := 823) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_827 (he : Even 827) :
    ∃ x : ℕ, arithDeriv x = 827 :=
  absurd he (by decide)
private theorem exists_828 (he : Even 828) :
    ∃ x : ℕ, arithDeriv x = 828 :=
  ⟨4115, by rw [show (4115:ℕ) = 5*823 by norm_num, ad_semiprime (p := 5) (q := 823) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_829 (he : Even 829) :
    ∃ x : ℕ, arithDeriv x = 829 :=
  absurd he (by decide)
private theorem exists_830 (he : Even 830) :
    ∃ x : ℕ, arithDeriv x = 830 :=
  ⟨2481, by rw [show (2481:ℕ) = 3*827 by norm_num, ad_semiprime (p := 3) (q := 827) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_831 (he : Even 831) :
    ∃ x : ℕ, arithDeriv x = 831 :=
  absurd he (by decide)
private theorem exists_832 (he : Even 832) :
    ∃ x : ℕ, arithDeriv x = 832 :=
  ⟨2487, by rw [show (2487:ℕ) = 3*829 by norm_num, ad_semiprime (p := 3) (q := 829) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_833 (he : Even 833) :
    ∃ x : ℕ, arithDeriv x = 833 :=
  absurd he (by decide)
private theorem exists_834 (he : Even 834) :
    ∃ x : ℕ, arithDeriv x = 834 :=
  ⟨4145, by rw [show (4145:ℕ) = 5*829 by norm_num, ad_semiprime (p := 5) (q := 829) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_835 (he : Even 835) :
    ∃ x : ℕ, arithDeriv x = 835 :=
  absurd he (by decide)
private theorem exists_836 (he : Even 836) :
    ∃ x : ℕ, arithDeriv x = 836 :=
  ⟨5803, by rw [show (5803:ℕ) = 7*829 by norm_num, ad_semiprime (p := 7) (q := 829) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_837 (he : Even 837) :
    ∃ x : ℕ, arithDeriv x = 837 :=
  absurd he (by decide)
private theorem exists_838 (he : Even 838) :
    ∃ x : ℕ, arithDeriv x = 838 :=
  ⟨9097, by rw [show (9097:ℕ) = 11*827 by norm_num, ad_semiprime (p := 11) (q := 827) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_839 (he : Even 839) :
    ∃ x : ℕ, arithDeriv x = 839 :=
  absurd he (by decide)
private theorem exists_840 (he : Even 840) :
    ∃ x : ℕ, arithDeriv x = 840 :=
  ⟨9119, by rw [show (9119:ℕ) = 11*829 by norm_num, ad_semiprime (p := 11) (q := 829) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_841 (he : Even 841) :
    ∃ x : ℕ, arithDeriv x = 841 :=
  absurd he (by decide)
private theorem exists_842 (he : Even 842) :
    ∃ x : ℕ, arithDeriv x = 842 :=
  ⟨2517, by rw [show (2517:ℕ) = 3*839 by norm_num, ad_semiprime (p := 3) (q := 839) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_843 (he : Even 843) :
    ∃ x : ℕ, arithDeriv x = 843 :=
  absurd he (by decide)
private theorem exists_844 (he : Even 844) :
    ∃ x : ℕ, arithDeriv x = 844 :=
  ⟨4195, by rw [show (4195:ℕ) = 5*839 by norm_num, ad_semiprime (p := 5) (q := 839) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_845 (he : Even 845) :
    ∃ x : ℕ, arithDeriv x = 845 :=
  absurd he (by decide)
private theorem exists_846 (he : Even 846) :
    ∃ x : ℕ, arithDeriv x = 846 :=
  ⟨5873, by rw [show (5873:ℕ) = 7*839 by norm_num, ad_semiprime (p := 7) (q := 839) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_847 (he : Even 847) :
    ∃ x : ℕ, arithDeriv x = 847 :=
  absurd he (by decide)
private theorem exists_848 (he : Even 848) :
    ∃ x : ℕ, arithDeriv x = 848 :=
  ⟨15751, by rw [show (15751:ℕ) = 19*829 by norm_num, ad_semiprime (p := 19) (q := 829) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_849 (he : Even 849) :
    ∃ x : ℕ, arithDeriv x = 849 :=
  absurd he (by decide)
private theorem exists_850 (he : Even 850) :
    ∃ x : ℕ, arithDeriv x = 850 :=
  ⟨9229, by rw [show (9229:ℕ) = 11*839 by norm_num, ad_semiprime (p := 11) (q := 839) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_851 (he : Even 851) :
    ∃ x : ℕ, arithDeriv x = 851 :=
  absurd he (by decide)
private theorem exists_852 (he : Even 852) :
    ∃ x : ℕ, arithDeriv x = 852 :=
  ⟨10907, by rw [show (10907:ℕ) = 13*839 by norm_num, ad_semiprime (p := 13) (q := 839) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_853 (he : Even 853) :
    ∃ x : ℕ, arithDeriv x = 853 :=
  absurd he (by decide)
private theorem exists_854 (he : Even 854) :
    ∃ x : ℕ, arithDeriv x = 854 :=
  ⟨25513, by rw [show (25513:ℕ) = 31*823 by norm_num, ad_semiprime (p := 31) (q := 823) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_855 (he : Even 855) :
    ∃ x : ℕ, arithDeriv x = 855 :=
  absurd he (by decide)
private theorem exists_856 (he : Even 856) :
    ∃ x : ℕ, arithDeriv x = 856 :=
  ⟨2559, by rw [show (2559:ℕ) = 3*853 by norm_num, ad_semiprime (p := 3) (q := 853) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_857 (he : Even 857) :
    ∃ x : ℕ, arithDeriv x = 857 :=
  absurd he (by decide)
private theorem exists_858 (he : Even 858) :
    ∃ x : ℕ, arithDeriv x = 858 :=
  ⟨4265, by rw [show (4265:ℕ) = 5*853 by norm_num, ad_semiprime (p := 5) (q := 853) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_859 (he : Even 859) :
    ∃ x : ℕ, arithDeriv x = 859 :=
  absurd he (by decide)
private theorem exists_860 (he : Even 860) :
    ∃ x : ℕ, arithDeriv x = 860 :=
  ⟨2571, by rw [show (2571:ℕ) = 3*857 by norm_num, ad_semiprime (p := 3) (q := 857) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_861 (he : Even 861) :
    ∃ x : ℕ, arithDeriv x = 861 :=
  absurd he (by decide)
private theorem exists_862 (he : Even 862) :
    ∃ x : ℕ, arithDeriv x = 862 :=
  ⟨2577, by rw [show (2577:ℕ) = 3*859 by norm_num, ad_semiprime (p := 3) (q := 859) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_863 (he : Even 863) :
    ∃ x : ℕ, arithDeriv x = 863 :=
  absurd he (by decide)
private theorem exists_864 (he : Even 864) :
    ∃ x : ℕ, arithDeriv x = 864 :=
  ⟨4295, by rw [show (4295:ℕ) = 5*859 by norm_num, ad_semiprime (p := 5) (q := 859) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_865 (he : Even 865) :
    ∃ x : ℕ, arithDeriv x = 865 :=
  absurd he (by decide)
private theorem exists_866 (he : Even 866) :
    ∃ x : ℕ, arithDeriv x = 866 :=
  ⟨2589, by rw [show (2589:ℕ) = 3*863 by norm_num, ad_semiprime (p := 3) (q := 863) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_867 (he : Even 867) :
    ∃ x : ℕ, arithDeriv x = 867 :=
  absurd he (by decide)
private theorem exists_868 (he : Even 868) :
    ∃ x : ℕ, arithDeriv x = 868 :=
  ⟨4315, by rw [show (4315:ℕ) = 5*863 by norm_num, ad_semiprime (p := 5) (q := 863) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_869 (he : Even 869) :
    ∃ x : ℕ, arithDeriv x = 869 :=
  absurd he (by decide)
private theorem exists_870 (he : Even 870) :
    ∃ x : ℕ, arithDeriv x = 870 :=
  ⟨6041, by rw [show (6041:ℕ) = 7*863 by norm_num, ad_semiprime (p := 7) (q := 863) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_871 (he : Even 871) :
    ∃ x : ℕ, arithDeriv x = 871 :=
  absurd he (by decide)
private theorem exists_872 (he : Even 872) :
    ∃ x : ℕ, arithDeriv x = 872 :=
  ⟨11167, by rw [show (11167:ℕ) = 13*859 by norm_num, ad_semiprime (p := 13) (q := 859) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_873 (he : Even 873) :
    ∃ x : ℕ, arithDeriv x = 873 :=
  absurd he (by decide)
private theorem exists_874 (he : Even 874) :
    ∃ x : ℕ, arithDeriv x = 874 :=
  ⟨9493, by rw [show (9493:ℕ) = 11*863 by norm_num, ad_semiprime (p := 11) (q := 863) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_875 (he : Even 875) :
    ∃ x : ℕ, arithDeriv x = 875 :=
  absurd he (by decide)
private theorem exists_876 (he : Even 876) :
    ∃ x : ℕ, arithDeriv x = 876 :=
  ⟨11219, by rw [show (11219:ℕ) = 13*863 by norm_num, ad_semiprime (p := 13) (q := 863) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_877 (he : Even 877) :
    ∃ x : ℕ, arithDeriv x = 877 :=
  absurd he (by decide)
private theorem exists_878 (he : Even 878) :
    ∃ x : ℕ, arithDeriv x = 878 :=
  ⟨16321, by rw [show (16321:ℕ) = 19*859 by norm_num, ad_semiprime (p := 19) (q := 859) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_879 (he : Even 879) :
    ∃ x : ℕ, arithDeriv x = 879 :=
  absurd he (by decide)
private theorem exists_880 (he : Even 880) :
    ∃ x : ℕ, arithDeriv x = 880 :=
  ⟨2631, by rw [show (2631:ℕ) = 3*877 by norm_num, ad_semiprime (p := 3) (q := 877) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_881 (he : Even 881) :
    ∃ x : ℕ, arithDeriv x = 881 :=
  absurd he (by decide)
private theorem exists_882 (he : Even 882) :
    ∃ x : ℕ, arithDeriv x = 882 :=
  ⟨4385, by rw [show (4385:ℕ) = 5*877 by norm_num, ad_semiprime (p := 5) (q := 877) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_883 (he : Even 883) :
    ∃ x : ℕ, arithDeriv x = 883 :=
  absurd he (by decide)
private theorem exists_884 (he : Even 884) :
    ∃ x : ℕ, arithDeriv x = 884 :=
  ⟨2643, by rw [show (2643:ℕ) = 3*881 by norm_num, ad_semiprime (p := 3) (q := 881) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_885 (he : Even 885) :
    ∃ x : ℕ, arithDeriv x = 885 :=
  absurd he (by decide)
private theorem exists_886 (he : Even 886) :
    ∃ x : ℕ, arithDeriv x = 886 :=
  ⟨2649, by rw [show (2649:ℕ) = 3*883 by norm_num, ad_semiprime (p := 3) (q := 883) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_887 (he : Even 887) :
    ∃ x : ℕ, arithDeriv x = 887 :=
  absurd he (by decide)
private theorem exists_888 (he : Even 888) :
    ∃ x : ℕ, arithDeriv x = 888 :=
  ⟨4415, by rw [show (4415:ℕ) = 5*883 by norm_num, ad_semiprime (p := 5) (q := 883) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_889 (he : Even 889) :
    ∃ x : ℕ, arithDeriv x = 889 :=
  absurd he (by decide)
private theorem exists_890 (he : Even 890) :
    ∃ x : ℕ, arithDeriv x = 890 :=
  ⟨2661, by rw [show (2661:ℕ) = 3*887 by norm_num, ad_semiprime (p := 3) (q := 887) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_891 (he : Even 891) :
    ∃ x : ℕ, arithDeriv x = 891 :=
  absurd he (by decide)
private theorem exists_892 (he : Even 892) :
    ∃ x : ℕ, arithDeriv x = 892 :=
  ⟨4435, by rw [show (4435:ℕ) = 5*887 by norm_num, ad_semiprime (p := 5) (q := 887) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_893 (he : Even 893) :
    ∃ x : ℕ, arithDeriv x = 893 :=
  absurd he (by decide)
private theorem exists_894 (he : Even 894) :
    ∃ x : ℕ, arithDeriv x = 894 :=
  ⟨6209, by rw [show (6209:ℕ) = 7*887 by norm_num, ad_semiprime (p := 7) (q := 887) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_895 (he : Even 895) :
    ∃ x : ℕ, arithDeriv x = 895 :=
  absurd he (by decide)
private theorem exists_896 (he : Even 896) :
    ∃ x : ℕ, arithDeriv x = 896 :=
  ⟨11479, by rw [show (11479:ℕ) = 13*883 by norm_num, ad_semiprime (p := 13) (q := 883) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_897 (he : Even 897) :
    ∃ x : ℕ, arithDeriv x = 897 :=
  absurd he (by decide)
private theorem exists_898 (he : Even 898) :
    ∃ x : ℕ, arithDeriv x = 898 :=
  ⟨9757, by rw [show (9757:ℕ) = 11*887 by norm_num, ad_semiprime (p := 11) (q := 887) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_899 (he : Even 899) :
    ∃ x : ℕ, arithDeriv x = 899 :=
  absurd he (by decide)
private theorem exists_900 (he : Even 900) :
    ∃ x : ℕ, arithDeriv x = 900 :=
  ⟨11531, by rw [show (11531:ℕ) = 13*887 by norm_num, ad_semiprime (p := 13) (q := 887) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_901 (he : Even 901) :
    ∃ x : ℕ, arithDeriv x = 901 :=
  absurd he (by decide)
private theorem exists_902 (he : Even 902) :
    ∃ x : ℕ, arithDeriv x = 902 :=
  ⟨16777, by rw [show (16777:ℕ) = 19*883 by norm_num, ad_semiprime (p := 19) (q := 883) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_903 (he : Even 903) :
    ∃ x : ℕ, arithDeriv x = 903 :=
  absurd he (by decide)
private theorem exists_904 (he : Even 904) :
    ∃ x : ℕ, arithDeriv x = 904 :=
  ⟨15079, by rw [show (15079:ℕ) = 17*887 by norm_num, ad_semiprime (p := 17) (q := 887) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_905 (he : Even 905) :
    ∃ x : ℕ, arithDeriv x = 905 :=
  absurd he (by decide)
private theorem exists_906 (he : Even 906) :
    ∃ x : ℕ, arithDeriv x = 906 :=
  ⟨16853, by rw [show (16853:ℕ) = 19*887 by norm_num, ad_semiprime (p := 19) (q := 887) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_907 (he : Even 907) :
    ∃ x : ℕ, arithDeriv x = 907 :=
  absurd he (by decide)
private theorem exists_908 (he : Even 908) :
    ∃ x : ℕ, arithDeriv x = 908 :=
  ⟨27187, by rw [show (27187:ℕ) = 31*877 by norm_num, ad_semiprime (p := 31) (q := 877) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_909 (he : Even 909) :
    ∃ x : ℕ, arithDeriv x = 909 :=
  absurd he (by decide)
private theorem exists_910 (he : Even 910) :
    ∃ x : ℕ, arithDeriv x = 910 :=
  ⟨2721, by rw [show (2721:ℕ) = 3*907 by norm_num, ad_semiprime (p := 3) (q := 907) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_911 (he : Even 911) :
    ∃ x : ℕ, arithDeriv x = 911 :=
  absurd he (by decide)
private theorem exists_912 (he : Even 912) :
    ∃ x : ℕ, arithDeriv x = 912 :=
  ⟨4535, by rw [show (4535:ℕ) = 5*907 by norm_num, ad_semiprime (p := 5) (q := 907) (by norm_num) (by norm_num) (by norm_num)]⟩

private theorem block_763_787 (k : ℕ) (hlo : 763 ≤ k) (hhi : k ≤ 787) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
private theorem block_788_812 (k : ℕ) (hlo : 788 ≤ k) (hhi : k ≤ 812) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
private theorem block_813_837 (k : ℕ) (hlo : 813 ≤ k) (hhi : k ≤ 837) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
private theorem block_838_862 (k : ℕ) (hlo : 838 ≤ k) (hhi : k ≤ 862) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
private theorem block_863_887 (k : ℕ) (hlo : 863 ≤ k) (hhi : k ≤ 887) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
private theorem block_888_912 (k : ℕ) (hlo : 888 ≤ k) (hhi : k ≤ 912) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 763 ≤ k) (hN : k ≤ 912) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  rcases Nat.lt_or_ge k 788 with h788 | h788
  · exact block_763_787 k hlo (Nat.lt_succ_iff.mp h788) h0
  rcases Nat.lt_or_ge k 813 with h813 | h813
  · exact block_788_812 k h788 (Nat.lt_succ_iff.mp h813) h0
  rcases Nat.lt_or_ge k 838 with h838 | h838
  · exact block_813_837 k h813 (Nat.lt_succ_iff.mp h838) h0
  rcases Nat.lt_or_ge k 863 with h863 | h863
  · exact block_838_862 k h838 (Nat.lt_succ_iff.mp h863) h0
  rcases Nat.lt_or_ge k 888 with h888 | h888
  · exact block_863_887 k h863 (Nat.lt_succ_iff.mp h888) h0
  exact block_888_912 k h888 hN h0

def H1 : Prop := ∀ k : ℕ, 762 < k → k ≤ 912 → Even k → ∃ x : ℕ, arithDeriv x = k

def H2 : Prop := ∀ k : ℕ, 912 < k → Even k → ∃ x : ℕ, arithDeriv x = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 763 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 912
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
