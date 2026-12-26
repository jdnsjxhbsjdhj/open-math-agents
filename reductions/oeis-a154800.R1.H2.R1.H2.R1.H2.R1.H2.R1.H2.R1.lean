import OMAReductions.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154800.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 934 (cases in [785, 934]). -/

namespace OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_785 (hp : ¬ (4709).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 785 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 775, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hp : ¬ (4715).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 786 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 776, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (hp : ¬ (4721).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 787 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4721) hp
private theorem exists_788 (hp : ¬ (4727).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 788 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hp : ¬ (4733).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 789 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4733) hp
private theorem exists_790 (hp : ¬ (4739).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 790 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (hp : ¬ (4745).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 791 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hp : ¬ (4751).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 792 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4751) hp
private theorem exists_793 (hp : ¬ (4757).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 793 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (hp : ¬ (4763).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 794 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 793, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (hp : ¬ (4769).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 795 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 793, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hp : ¬ (4775).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 796 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 793, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (hp : ¬ (4781).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 797 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hp : ¬ (4787).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 798 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4787) hp
private theorem exists_799 (hp : ¬ (4793).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 799 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4793) hp
private theorem exists_800 (hp : ¬ (4799).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 800 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4799) hp
private theorem exists_801 (hp : ¬ (4805).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 801 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 800, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (hp : ¬ (4811).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 802 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 800, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hp : ¬ (4817).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 803 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4817) hp
private theorem exists_804 (hp : ¬ (4823).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 804 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (hp : ¬ (4829).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 805 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (hp : ¬ (4835).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 806 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 805, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hp : ¬ (4841).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 807 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 805, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hp : ¬ (4847).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 808 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 805, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (hp : ¬ (4853).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 809 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hp : ¬ (4859).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 810 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 805, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hp : ¬ (4865).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 811 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hp : ¬ (4871).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 812 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4871) hp
private theorem exists_813 (hp : ¬ (4877).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 813 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4877) hp
private theorem exists_814 (hp : ¬ (4883).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 814 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨12, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hp : ¬ (4889).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 815 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4889) hp
private theorem exists_816 (hp : ¬ (4895).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 816 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (hp : ¬ (4901).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 817 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (hp : ¬ (4907).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 818 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 817, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hp : ¬ (4913).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 819 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 818, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hp : ¬ (4919).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 820 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4919) hp
private theorem exists_821 (hp : ¬ (4925).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 821 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 818, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hp : ¬ (4931).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 822 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4931) hp
private theorem exists_823 (hp : ¬ (4937).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 823 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4937) hp
private theorem exists_824 (hp : ¬ (4943).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 824 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4943) hp
private theorem exists_825 (hp : ¬ (4949).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 825 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 822, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (hp : ¬ (4955).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 826 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 825, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hp : ¬ (4961).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 827 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 826, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (hp : ¬ (4967).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 828 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4967) hp
private theorem exists_829 (hp : ¬ (4973).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 829 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 4973) hp
private theorem exists_830 (hp : ¬ (4979).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 830 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hp : ¬ (4985).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 831 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (hp : ¬ (4991).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 832 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (hp : ¬ (4997).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 833 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 832, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hp : ¬ (5003).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 834 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5003) hp
private theorem exists_835 (hp : ¬ (5009).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 835 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5009) hp
private theorem exists_836 (hp : ¬ (5015).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 836 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hp : ¬ (5021).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 837 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5021) hp
private theorem exists_838 (hp : ¬ (5027).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 838 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 837, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hp : ¬ (5033).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 839 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 837, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hp : ¬ (5039).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 840 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5039) hp
private theorem exists_841 (hp : ¬ (5045).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 841 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 835, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (hp : ¬ (5051).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 842 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5051) hp
private theorem exists_843 (hp : ¬ (5057).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 843 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 837, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hp : ¬ (5063).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 844 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hp : ¬ (5069).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 845 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (hp : ¬ (5075).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 846 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (hp : ¬ (5081).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 847 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5081) hp
private theorem exists_848 (hp : ¬ (5087).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 848 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5087) hp
private theorem exists_849 (hp : ¬ (5093).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 849 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 846, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (hp : ¬ (5099).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 850 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5099) hp
private theorem exists_851 (hp : ¬ (5105).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 851 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 850, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (hp : ¬ (5111).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 852 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 851, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (hp : ¬ (5117).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 853 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 852, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hp : ¬ (5123).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 854 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hp : ¬ (5129).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 855 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hp : ¬ (5135).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 856 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hp : ¬ (5141).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 857 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 852, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hp : ¬ (5147).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 858 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5147) hp
private theorem exists_859 (hp : ¬ (5153).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 859 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5153) hp
private theorem exists_860 (hp : ¬ (5159).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 860 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hp : ¬ (5165).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 861 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 851, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hp : ¬ (5171).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 862 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5171) hp
private theorem exists_863 (hp : ¬ (5177).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 863 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hp : ¬ (5183).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 864 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (hp : ¬ (5189).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 865 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5189) hp
private theorem exists_866 (hp : ¬ (5195).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 866 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hp : ¬ (5201).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 867 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 866, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (hp : ¬ (5207).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 868 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 866, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hp : ¬ (5213).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 869 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 868, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hp : ¬ (5219).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 870 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 868, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (hp : ¬ (5225).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 871 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 868, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (hp : ¬ (5231).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 872 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5231) hp
private theorem exists_873 (hp : ¬ (5237).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 873 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5237) hp
private theorem exists_874 (hp : ¬ (5243).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 874 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hp : ¬ (5249).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 875 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (hp : ¬ (5255).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 876 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hp : ¬ (5261).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 877 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5261) hp
private theorem exists_878 (hp : ¬ (5267).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 878 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hp : ¬ (5273).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 879 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5273) hp
private theorem exists_880 (hp : ¬ (5279).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 880 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5279) hp
private theorem exists_881 (hp : ¬ (5285).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 881 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 880, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hp : ¬ (5291).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 882 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 880, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (hp : ¬ (5297).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 883 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5297) hp
private theorem exists_884 (hp : ¬ (5303).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 884 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5303) hp
private theorem exists_885 (hp : ¬ (5309).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 885 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5309) hp
private theorem exists_886 (hp : ¬ (5315).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 886 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 880, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (hp : ¬ (5321).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 887 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 880, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hp : ¬ (5327).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 888 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (hp : ¬ (5333).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 889 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5333) hp
private theorem exists_890 (hp : ¬ (5339).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 890 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (hp : ¬ (5345).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 891 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨11, 880, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hp : ¬ (5351).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 892 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5351) hp
private theorem exists_893 (hp : ¬ (5357).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 893 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hp : ¬ (5363).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 894 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (hp : ¬ (5369).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 895 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨23, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (hp : ¬ (5375).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 896 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (hp : ¬ (5381).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 897 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5381) hp
private theorem exists_898 (hp : ¬ (5387).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 898 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5387) hp
private theorem exists_899 (hp : ¬ (5393).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 899 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5393) hp
private theorem exists_900 (hp : ¬ (5399).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 900 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5399) hp
private theorem exists_901 (hp : ¬ (5405).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 901 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hp : ¬ (5411).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 902 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hp : ¬ (5417).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 903 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5417) hp
private theorem exists_904 (hp : ¬ (5423).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 904 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 903, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (hp : ¬ (5429).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 905 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 903, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hp : ¬ (5435).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 906 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 905, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (hp : ¬ (5441).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 907 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5441) hp
private theorem exists_908 (hp : ¬ (5447).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 908 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hp : ¬ (5453).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 909 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 908, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hp : ¬ (5459).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 910 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 908, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hp : ¬ (5465).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 911 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 908, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hp : ¬ (5471).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 912 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5471) hp
private theorem exists_913 (hp : ¬ (5477).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 913 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5477) hp
private theorem exists_914 (hp : ¬ (5483).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 914 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5483) hp
private theorem exists_915 (hp : ¬ (5489).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 915 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hp : ¬ (5495).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 916 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hp : ¬ (5501).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 917 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5501) hp
private theorem exists_918 (hp : ¬ (5507).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 918 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5507) hp
private theorem exists_919 (hp : ¬ (5513).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 919 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 917, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hp : ¬ (5519).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 920 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5519) hp
private theorem exists_921 (hp : ¬ (5525).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 921 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 920, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (hp : ¬ (5531).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 922 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5531) hp
private theorem exists_923 (hp : ¬ (5537).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 923 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hp : ¬ (5543).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 924 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hp : ¬ (5549).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 925 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 920, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (hp : ¬ (5555).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 926 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hp : ¬ (5561).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 927 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 926, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (hp : ¬ (5567).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 928 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 927, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (hp : ¬ (5573).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 929 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5573) hp
private theorem exists_930 (hp : ¬ (5579).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 930 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 928, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hp : ¬ (5585).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 931 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (hp : ¬ (5591).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 932 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5591) hp
private theorem exists_933 (hp : ¬ (5597).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 933 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hp : ¬ (5603).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 934 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 928, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_785_809 (k : ℕ) (hlo : 785 ≤ k) (hhi : k ≤ 809) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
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
private theorem block_810_834 (k : ℕ) (hlo : 810 ≤ k) (hhi : k ≤ 834) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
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
private theorem block_835_859 (k : ℕ) (hlo : 835 ≤ k) (hhi : k ≤ 859) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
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
private theorem block_860_884 (k : ℕ) (hlo : 860 ≤ k) (hhi : k ≤ 884) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
private theorem block_885_909 (k : ℕ) (hlo : 885 ≤ k) (hhi : k ≤ 909) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
private theorem block_910_934 (k : ℕ) (hlo : 910 ≤ k) (hhi : k ≤ 934) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0

private theorem of_range (k : ℕ) (hlo : 785 ≤ k) (hN : k ≤ 934) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  rcases Nat.lt_or_ge k 810 with h810 | h810
  · exact block_785_809 k hlo (Nat.lt_succ_iff.mp h810) h0
  rcases Nat.lt_or_ge k 835 with h835 | h835
  · exact block_810_834 k h810 (Nat.lt_succ_iff.mp h835) h0
  rcases Nat.lt_or_ge k 860 with h860 | h860
  · exact block_835_859 k h835 (Nat.lt_succ_iff.mp h860) h0
  rcases Nat.lt_or_ge k 885 with h885 | h885
  · exact block_860_884 k h860 (Nat.lt_succ_iff.mp h885) h0
  rcases Nat.lt_or_ge k 910 with h910 | h910
  · exact block_885_909 k h885 (Nat.lt_succ_iff.mp h910) h0
  exact block_910_934 k h910 hN h0

def H1 : Prop := ∀ k : ℕ, 784 < k → k ≤ 934 → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

def H2 : Prop := ∀ k : ℕ, 934 < k → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 785 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 934
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
