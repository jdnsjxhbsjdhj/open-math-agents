import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA110835.conjecture.R2.H2.R1.H1.R1.H2.R1.H2.R1 at x = 950 (cases in [801, 950]). -/

namespace OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 : ∃ p : ℕ, p.Prime ∧ 801 < p ∧ p ≤ 801 + (801).sqrt + 3 + 3 * (2 * (801).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (801).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (801).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (801)])
  omega
private theorem exists_802 : ∃ p : ℕ, p.Prime ∧ 802 < p ∧ p ≤ 802 + (802).sqrt + 3 + 3 * (2 * (802).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (802).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (802).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (802)])
  omega
private theorem exists_803 : ∃ p : ℕ, p.Prime ∧ 803 < p ∧ p ≤ 803 + (803).sqrt + 3 + 3 * (2 * (803).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (803).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (803).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (803)])
  omega
private theorem exists_804 : ∃ p : ℕ, p.Prime ∧ 804 < p ∧ p ≤ 804 + (804).sqrt + 3 + 3 * (2 * (804).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (804).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (804).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (804)])
  omega
private theorem exists_805 : ∃ p : ℕ, p.Prime ∧ 805 < p ∧ p ≤ 805 + (805).sqrt + 3 + 3 * (2 * (805).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (805).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (805).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (805)])
  omega
private theorem exists_806 : ∃ p : ℕ, p.Prime ∧ 806 < p ∧ p ≤ 806 + (806).sqrt + 3 + 3 * (2 * (806).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (806).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (806).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (806)])
  omega
private theorem exists_807 : ∃ p : ℕ, p.Prime ∧ 807 < p ∧ p ≤ 807 + (807).sqrt + 3 + 3 * (2 * (807).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (807).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (807).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (807)])
  omega
private theorem exists_808 : ∃ p : ℕ, p.Prime ∧ 808 < p ∧ p ≤ 808 + (808).sqrt + 3 + 3 * (2 * (808).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (808).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (808).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (808)])
  omega
private theorem exists_809 : ∃ p : ℕ, p.Prime ∧ 809 < p ∧ p ≤ 809 + (809).sqrt + 3 + 3 * (2 * (809).sqrt + 3).sqrt := by
  refine ⟨811, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (809).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (809).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (809)])
  omega
private theorem exists_810 : ∃ p : ℕ, p.Prime ∧ 810 < p ∧ p ≤ 810 + (810).sqrt + 3 + 3 * (2 * (810).sqrt + 3).sqrt := by
  refine ⟨811, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (810).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (810).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (810)])
  omega
private theorem exists_811 : ∃ p : ℕ, p.Prime ∧ 811 < p ∧ p ≤ 811 + (811).sqrt + 3 + 3 * (2 * (811).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (811).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (811).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (811)])
  omega
private theorem exists_812 : ∃ p : ℕ, p.Prime ∧ 812 < p ∧ p ≤ 812 + (812).sqrt + 3 + 3 * (2 * (812).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (812).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (812).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (812)])
  omega
private theorem exists_813 : ∃ p : ℕ, p.Prime ∧ 813 < p ∧ p ≤ 813 + (813).sqrt + 3 + 3 * (2 * (813).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (813).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (813).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (813)])
  omega
private theorem exists_814 : ∃ p : ℕ, p.Prime ∧ 814 < p ∧ p ≤ 814 + (814).sqrt + 3 + 3 * (2 * (814).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (814).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (814).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (814)])
  omega
private theorem exists_815 : ∃ p : ℕ, p.Prime ∧ 815 < p ∧ p ≤ 815 + (815).sqrt + 3 + 3 * (2 * (815).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (815).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (815).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (815)])
  omega
private theorem exists_816 : ∃ p : ℕ, p.Prime ∧ 816 < p ∧ p ≤ 816 + (816).sqrt + 3 + 3 * (2 * (816).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (816).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (816).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (816)])
  omega
private theorem exists_817 : ∃ p : ℕ, p.Prime ∧ 817 < p ∧ p ≤ 817 + (817).sqrt + 3 + 3 * (2 * (817).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (817).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (817).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (817)])
  omega
private theorem exists_818 : ∃ p : ℕ, p.Prime ∧ 818 < p ∧ p ≤ 818 + (818).sqrt + 3 + 3 * (2 * (818).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (818).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (818).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (818)])
  omega
private theorem exists_819 : ∃ p : ℕ, p.Prime ∧ 819 < p ∧ p ≤ 819 + (819).sqrt + 3 + 3 * (2 * (819).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (819).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (819).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (819)])
  omega
private theorem exists_820 : ∃ p : ℕ, p.Prime ∧ 820 < p ∧ p ≤ 820 + (820).sqrt + 3 + 3 * (2 * (820).sqrt + 3).sqrt := by
  refine ⟨821, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (820).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (820).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (820)])
  omega
private theorem exists_821 : ∃ p : ℕ, p.Prime ∧ 821 < p ∧ p ≤ 821 + (821).sqrt + 3 + 3 * (2 * (821).sqrt + 3).sqrt := by
  refine ⟨823, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (821).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (821).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (821)])
  omega
private theorem exists_822 : ∃ p : ℕ, p.Prime ∧ 822 < p ∧ p ≤ 822 + (822).sqrt + 3 + 3 * (2 * (822).sqrt + 3).sqrt := by
  refine ⟨823, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (822).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (822).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (822)])
  omega
private theorem exists_823 : ∃ p : ℕ, p.Prime ∧ 823 < p ∧ p ≤ 823 + (823).sqrt + 3 + 3 * (2 * (823).sqrt + 3).sqrt := by
  refine ⟨827, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (823).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (823).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (823)])
  omega
private theorem exists_824 : ∃ p : ℕ, p.Prime ∧ 824 < p ∧ p ≤ 824 + (824).sqrt + 3 + 3 * (2 * (824).sqrt + 3).sqrt := by
  refine ⟨827, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (824).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (824).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (824)])
  omega
private theorem exists_825 : ∃ p : ℕ, p.Prime ∧ 825 < p ∧ p ≤ 825 + (825).sqrt + 3 + 3 * (2 * (825).sqrt + 3).sqrt := by
  refine ⟨827, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (825).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (825).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (825)])
  omega
private theorem exists_826 : ∃ p : ℕ, p.Prime ∧ 826 < p ∧ p ≤ 826 + (826).sqrt + 3 + 3 * (2 * (826).sqrt + 3).sqrt := by
  refine ⟨827, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (826).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (826).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (826)])
  omega
private theorem exists_827 : ∃ p : ℕ, p.Prime ∧ 827 < p ∧ p ≤ 827 + (827).sqrt + 3 + 3 * (2 * (827).sqrt + 3).sqrt := by
  refine ⟨829, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (827).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (827).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (827)])
  omega
private theorem exists_828 : ∃ p : ℕ, p.Prime ∧ 828 < p ∧ p ≤ 828 + (828).sqrt + 3 + 3 * (2 * (828).sqrt + 3).sqrt := by
  refine ⟨829, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (828).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (828).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (828)])
  omega
private theorem exists_829 : ∃ p : ℕ, p.Prime ∧ 829 < p ∧ p ≤ 829 + (829).sqrt + 3 + 3 * (2 * (829).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (829).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (829).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (829)])
  omega
private theorem exists_830 : ∃ p : ℕ, p.Prime ∧ 830 < p ∧ p ≤ 830 + (830).sqrt + 3 + 3 * (2 * (830).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (830).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (830).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (830)])
  omega
private theorem exists_831 : ∃ p : ℕ, p.Prime ∧ 831 < p ∧ p ≤ 831 + (831).sqrt + 3 + 3 * (2 * (831).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (831).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (831).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (831)])
  omega
private theorem exists_832 : ∃ p : ℕ, p.Prime ∧ 832 < p ∧ p ≤ 832 + (832).sqrt + 3 + 3 * (2 * (832).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (832).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (832).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (832)])
  omega
private theorem exists_833 : ∃ p : ℕ, p.Prime ∧ 833 < p ∧ p ≤ 833 + (833).sqrt + 3 + 3 * (2 * (833).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (833).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (833).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (833)])
  omega
private theorem exists_834 : ∃ p : ℕ, p.Prime ∧ 834 < p ∧ p ≤ 834 + (834).sqrt + 3 + 3 * (2 * (834).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (834).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (834).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (834)])
  omega
private theorem exists_835 : ∃ p : ℕ, p.Prime ∧ 835 < p ∧ p ≤ 835 + (835).sqrt + 3 + 3 * (2 * (835).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (835).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (835).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (835)])
  omega
private theorem exists_836 : ∃ p : ℕ, p.Prime ∧ 836 < p ∧ p ≤ 836 + (836).sqrt + 3 + 3 * (2 * (836).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (836).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (836).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (836)])
  omega
private theorem exists_837 : ∃ p : ℕ, p.Prime ∧ 837 < p ∧ p ≤ 837 + (837).sqrt + 3 + 3 * (2 * (837).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (837).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (837).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (837)])
  omega
private theorem exists_838 : ∃ p : ℕ, p.Prime ∧ 838 < p ∧ p ≤ 838 + (838).sqrt + 3 + 3 * (2 * (838).sqrt + 3).sqrt := by
  refine ⟨839, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (838).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (838).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (838)])
  omega
private theorem exists_839 : ∃ p : ℕ, p.Prime ∧ 839 < p ∧ p ≤ 839 + (839).sqrt + 3 + 3 * (2 * (839).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (839).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (839).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (839)])
  omega
private theorem exists_840 : ∃ p : ℕ, p.Prime ∧ 840 < p ∧ p ≤ 840 + (840).sqrt + 3 + 3 * (2 * (840).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (840).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (840).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (840)])
  omega
private theorem exists_841 : ∃ p : ℕ, p.Prime ∧ 841 < p ∧ p ≤ 841 + (841).sqrt + 3 + 3 * (2 * (841).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (841).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (841).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (841)])
  omega
private theorem exists_842 : ∃ p : ℕ, p.Prime ∧ 842 < p ∧ p ≤ 842 + (842).sqrt + 3 + 3 * (2 * (842).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (842).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (842).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (842)])
  omega
private theorem exists_843 : ∃ p : ℕ, p.Prime ∧ 843 < p ∧ p ≤ 843 + (843).sqrt + 3 + 3 * (2 * (843).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (843).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (843).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (843)])
  omega
private theorem exists_844 : ∃ p : ℕ, p.Prime ∧ 844 < p ∧ p ≤ 844 + (844).sqrt + 3 + 3 * (2 * (844).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (844).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (844).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (844)])
  omega
private theorem exists_845 : ∃ p : ℕ, p.Prime ∧ 845 < p ∧ p ≤ 845 + (845).sqrt + 3 + 3 * (2 * (845).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (845).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (845).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (845)])
  omega
private theorem exists_846 : ∃ p : ℕ, p.Prime ∧ 846 < p ∧ p ≤ 846 + (846).sqrt + 3 + 3 * (2 * (846).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (846).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (846).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (846)])
  omega
private theorem exists_847 : ∃ p : ℕ, p.Prime ∧ 847 < p ∧ p ≤ 847 + (847).sqrt + 3 + 3 * (2 * (847).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (847).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (847).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (847)])
  omega
private theorem exists_848 : ∃ p : ℕ, p.Prime ∧ 848 < p ∧ p ≤ 848 + (848).sqrt + 3 + 3 * (2 * (848).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (848).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (848).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (848)])
  omega
private theorem exists_849 : ∃ p : ℕ, p.Prime ∧ 849 < p ∧ p ≤ 849 + (849).sqrt + 3 + 3 * (2 * (849).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (849).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (849).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (849)])
  omega
private theorem exists_850 : ∃ p : ℕ, p.Prime ∧ 850 < p ∧ p ≤ 850 + (850).sqrt + 3 + 3 * (2 * (850).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (850).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (850).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (850)])
  omega
private theorem exists_851 : ∃ p : ℕ, p.Prime ∧ 851 < p ∧ p ≤ 851 + (851).sqrt + 3 + 3 * (2 * (851).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (851).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (851).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (851)])
  omega
private theorem exists_852 : ∃ p : ℕ, p.Prime ∧ 852 < p ∧ p ≤ 852 + (852).sqrt + 3 + 3 * (2 * (852).sqrt + 3).sqrt := by
  refine ⟨853, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (852).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (852).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (852)])
  omega
private theorem exists_853 : ∃ p : ℕ, p.Prime ∧ 853 < p ∧ p ≤ 853 + (853).sqrt + 3 + 3 * (2 * (853).sqrt + 3).sqrt := by
  refine ⟨857, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (853).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (853).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (853)])
  omega
private theorem exists_854 : ∃ p : ℕ, p.Prime ∧ 854 < p ∧ p ≤ 854 + (854).sqrt + 3 + 3 * (2 * (854).sqrt + 3).sqrt := by
  refine ⟨857, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (854).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (854).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (854)])
  omega
private theorem exists_855 : ∃ p : ℕ, p.Prime ∧ 855 < p ∧ p ≤ 855 + (855).sqrt + 3 + 3 * (2 * (855).sqrt + 3).sqrt := by
  refine ⟨857, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (855).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (855).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (855)])
  omega
private theorem exists_856 : ∃ p : ℕ, p.Prime ∧ 856 < p ∧ p ≤ 856 + (856).sqrt + 3 + 3 * (2 * (856).sqrt + 3).sqrt := by
  refine ⟨857, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (856).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (856).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (856)])
  omega
private theorem exists_857 : ∃ p : ℕ, p.Prime ∧ 857 < p ∧ p ≤ 857 + (857).sqrt + 3 + 3 * (2 * (857).sqrt + 3).sqrt := by
  refine ⟨859, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (857).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (857).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (857)])
  omega
private theorem exists_858 : ∃ p : ℕ, p.Prime ∧ 858 < p ∧ p ≤ 858 + (858).sqrt + 3 + 3 * (2 * (858).sqrt + 3).sqrt := by
  refine ⟨859, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (858).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (858).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (858)])
  omega
private theorem exists_859 : ∃ p : ℕ, p.Prime ∧ 859 < p ∧ p ≤ 859 + (859).sqrt + 3 + 3 * (2 * (859).sqrt + 3).sqrt := by
  refine ⟨863, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (859).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (859).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (859)])
  omega
private theorem exists_860 : ∃ p : ℕ, p.Prime ∧ 860 < p ∧ p ≤ 860 + (860).sqrt + 3 + 3 * (2 * (860).sqrt + 3).sqrt := by
  refine ⟨863, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (860).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (860).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (860)])
  omega
private theorem exists_861 : ∃ p : ℕ, p.Prime ∧ 861 < p ∧ p ≤ 861 + (861).sqrt + 3 + 3 * (2 * (861).sqrt + 3).sqrt := by
  refine ⟨863, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (861).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (861).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (861)])
  omega
private theorem exists_862 : ∃ p : ℕ, p.Prime ∧ 862 < p ∧ p ≤ 862 + (862).sqrt + 3 + 3 * (2 * (862).sqrt + 3).sqrt := by
  refine ⟨863, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (862).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (862).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (862)])
  omega
private theorem exists_863 : ∃ p : ℕ, p.Prime ∧ 863 < p ∧ p ≤ 863 + (863).sqrt + 3 + 3 * (2 * (863).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (863).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (863).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (863)])
  omega
private theorem exists_864 : ∃ p : ℕ, p.Prime ∧ 864 < p ∧ p ≤ 864 + (864).sqrt + 3 + 3 * (2 * (864).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (864).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (864).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (864)])
  omega
private theorem exists_865 : ∃ p : ℕ, p.Prime ∧ 865 < p ∧ p ≤ 865 + (865).sqrt + 3 + 3 * (2 * (865).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (865).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (865).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (865)])
  omega
private theorem exists_866 : ∃ p : ℕ, p.Prime ∧ 866 < p ∧ p ≤ 866 + (866).sqrt + 3 + 3 * (2 * (866).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (866).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (866).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (866)])
  omega
private theorem exists_867 : ∃ p : ℕ, p.Prime ∧ 867 < p ∧ p ≤ 867 + (867).sqrt + 3 + 3 * (2 * (867).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (867).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (867).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (867)])
  omega
private theorem exists_868 : ∃ p : ℕ, p.Prime ∧ 868 < p ∧ p ≤ 868 + (868).sqrt + 3 + 3 * (2 * (868).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (868).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (868).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (868)])
  omega
private theorem exists_869 : ∃ p : ℕ, p.Prime ∧ 869 < p ∧ p ≤ 869 + (869).sqrt + 3 + 3 * (2 * (869).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (869).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (869).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (869)])
  omega
private theorem exists_870 : ∃ p : ℕ, p.Prime ∧ 870 < p ∧ p ≤ 870 + (870).sqrt + 3 + 3 * (2 * (870).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (870).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (870).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (870)])
  omega
private theorem exists_871 : ∃ p : ℕ, p.Prime ∧ 871 < p ∧ p ≤ 871 + (871).sqrt + 3 + 3 * (2 * (871).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (871).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (871).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (871)])
  omega
private theorem exists_872 : ∃ p : ℕ, p.Prime ∧ 872 < p ∧ p ≤ 872 + (872).sqrt + 3 + 3 * (2 * (872).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (872).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (872).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (872)])
  omega
private theorem exists_873 : ∃ p : ℕ, p.Prime ∧ 873 < p ∧ p ≤ 873 + (873).sqrt + 3 + 3 * (2 * (873).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (873).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (873).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (873)])
  omega
private theorem exists_874 : ∃ p : ℕ, p.Prime ∧ 874 < p ∧ p ≤ 874 + (874).sqrt + 3 + 3 * (2 * (874).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (874).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (874).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (874)])
  omega
private theorem exists_875 : ∃ p : ℕ, p.Prime ∧ 875 < p ∧ p ≤ 875 + (875).sqrt + 3 + 3 * (2 * (875).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (875).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (875).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (875)])
  omega
private theorem exists_876 : ∃ p : ℕ, p.Prime ∧ 876 < p ∧ p ≤ 876 + (876).sqrt + 3 + 3 * (2 * (876).sqrt + 3).sqrt := by
  refine ⟨877, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (876).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (876).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (876)])
  omega
private theorem exists_877 : ∃ p : ℕ, p.Prime ∧ 877 < p ∧ p ≤ 877 + (877).sqrt + 3 + 3 * (2 * (877).sqrt + 3).sqrt := by
  refine ⟨881, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (877).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (877).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (877)])
  omega
private theorem exists_878 : ∃ p : ℕ, p.Prime ∧ 878 < p ∧ p ≤ 878 + (878).sqrt + 3 + 3 * (2 * (878).sqrt + 3).sqrt := by
  refine ⟨881, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (878).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (878).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (878)])
  omega
private theorem exists_879 : ∃ p : ℕ, p.Prime ∧ 879 < p ∧ p ≤ 879 + (879).sqrt + 3 + 3 * (2 * (879).sqrt + 3).sqrt := by
  refine ⟨881, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (879).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (879).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (879)])
  omega
private theorem exists_880 : ∃ p : ℕ, p.Prime ∧ 880 < p ∧ p ≤ 880 + (880).sqrt + 3 + 3 * (2 * (880).sqrt + 3).sqrt := by
  refine ⟨881, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (880).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (880).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (880)])
  omega
private theorem exists_881 : ∃ p : ℕ, p.Prime ∧ 881 < p ∧ p ≤ 881 + (881).sqrt + 3 + 3 * (2 * (881).sqrt + 3).sqrt := by
  refine ⟨883, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (881).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (881).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (881)])
  omega
private theorem exists_882 : ∃ p : ℕ, p.Prime ∧ 882 < p ∧ p ≤ 882 + (882).sqrt + 3 + 3 * (2 * (882).sqrt + 3).sqrt := by
  refine ⟨883, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (882).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (882).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (882)])
  omega
private theorem exists_883 : ∃ p : ℕ, p.Prime ∧ 883 < p ∧ p ≤ 883 + (883).sqrt + 3 + 3 * (2 * (883).sqrt + 3).sqrt := by
  refine ⟨887, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (883).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (883).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (883)])
  omega
private theorem exists_884 : ∃ p : ℕ, p.Prime ∧ 884 < p ∧ p ≤ 884 + (884).sqrt + 3 + 3 * (2 * (884).sqrt + 3).sqrt := by
  refine ⟨887, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (884).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (884).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (884)])
  omega
private theorem exists_885 : ∃ p : ℕ, p.Prime ∧ 885 < p ∧ p ≤ 885 + (885).sqrt + 3 + 3 * (2 * (885).sqrt + 3).sqrt := by
  refine ⟨887, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (885).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (885).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (885)])
  omega
private theorem exists_886 : ∃ p : ℕ, p.Prime ∧ 886 < p ∧ p ≤ 886 + (886).sqrt + 3 + 3 * (2 * (886).sqrt + 3).sqrt := by
  refine ⟨887, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (886).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (886).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (886)])
  omega
private theorem exists_887 : ∃ p : ℕ, p.Prime ∧ 887 < p ∧ p ≤ 887 + (887).sqrt + 3 + 3 * (2 * (887).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (887).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (887).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (887)])
  omega
private theorem exists_888 : ∃ p : ℕ, p.Prime ∧ 888 < p ∧ p ≤ 888 + (888).sqrt + 3 + 3 * (2 * (888).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (888).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (888).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (888)])
  omega
private theorem exists_889 : ∃ p : ℕ, p.Prime ∧ 889 < p ∧ p ≤ 889 + (889).sqrt + 3 + 3 * (2 * (889).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (889).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (889).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (889)])
  omega
private theorem exists_890 : ∃ p : ℕ, p.Prime ∧ 890 < p ∧ p ≤ 890 + (890).sqrt + 3 + 3 * (2 * (890).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (890).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (890).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (890)])
  omega
private theorem exists_891 : ∃ p : ℕ, p.Prime ∧ 891 < p ∧ p ≤ 891 + (891).sqrt + 3 + 3 * (2 * (891).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (891).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (891).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (891)])
  omega
private theorem exists_892 : ∃ p : ℕ, p.Prime ∧ 892 < p ∧ p ≤ 892 + (892).sqrt + 3 + 3 * (2 * (892).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (892).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (892).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (892)])
  omega
private theorem exists_893 : ∃ p : ℕ, p.Prime ∧ 893 < p ∧ p ≤ 893 + (893).sqrt + 3 + 3 * (2 * (893).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (893).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (893).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (893)])
  omega
private theorem exists_894 : ∃ p : ℕ, p.Prime ∧ 894 < p ∧ p ≤ 894 + (894).sqrt + 3 + 3 * (2 * (894).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (894).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (894).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (894)])
  omega
private theorem exists_895 : ∃ p : ℕ, p.Prime ∧ 895 < p ∧ p ≤ 895 + (895).sqrt + 3 + 3 * (2 * (895).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (895).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (895).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (895)])
  omega
private theorem exists_896 : ∃ p : ℕ, p.Prime ∧ 896 < p ∧ p ≤ 896 + (896).sqrt + 3 + 3 * (2 * (896).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (896).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (896).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (896)])
  omega
private theorem exists_897 : ∃ p : ℕ, p.Prime ∧ 897 < p ∧ p ≤ 897 + (897).sqrt + 3 + 3 * (2 * (897).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (897).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (897).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (897)])
  omega
private theorem exists_898 : ∃ p : ℕ, p.Prime ∧ 898 < p ∧ p ≤ 898 + (898).sqrt + 3 + 3 * (2 * (898).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (898).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (898).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (898)])
  omega
private theorem exists_899 : ∃ p : ℕ, p.Prime ∧ 899 < p ∧ p ≤ 899 + (899).sqrt + 3 + 3 * (2 * (899).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 29 ≤ (899).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (899).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (899)])
  omega
private theorem exists_900 : ∃ p : ℕ, p.Prime ∧ 900 < p ∧ p ≤ 900 + (900).sqrt + 3 + 3 * (2 * (900).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (900).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (900).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (900)])
  omega
private theorem exists_901 : ∃ p : ℕ, p.Prime ∧ 901 < p ∧ p ≤ 901 + (901).sqrt + 3 + 3 * (2 * (901).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (901).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (901).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (901)])
  omega
private theorem exists_902 : ∃ p : ℕ, p.Prime ∧ 902 < p ∧ p ≤ 902 + (902).sqrt + 3 + 3 * (2 * (902).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (902).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (902).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (902)])
  omega
private theorem exists_903 : ∃ p : ℕ, p.Prime ∧ 903 < p ∧ p ≤ 903 + (903).sqrt + 3 + 3 * (2 * (903).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (903).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (903).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (903)])
  omega
private theorem exists_904 : ∃ p : ℕ, p.Prime ∧ 904 < p ∧ p ≤ 904 + (904).sqrt + 3 + 3 * (2 * (904).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (904).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (904).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (904)])
  omega
private theorem exists_905 : ∃ p : ℕ, p.Prime ∧ 905 < p ∧ p ≤ 905 + (905).sqrt + 3 + 3 * (2 * (905).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (905).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (905).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (905)])
  omega
private theorem exists_906 : ∃ p : ℕ, p.Prime ∧ 906 < p ∧ p ≤ 906 + (906).sqrt + 3 + 3 * (2 * (906).sqrt + 3).sqrt := by
  refine ⟨907, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (906).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (906).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (906)])
  omega
private theorem exists_907 : ∃ p : ℕ, p.Prime ∧ 907 < p ∧ p ≤ 907 + (907).sqrt + 3 + 3 * (2 * (907).sqrt + 3).sqrt := by
  refine ⟨911, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (907).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (907).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (907)])
  omega
private theorem exists_908 : ∃ p : ℕ, p.Prime ∧ 908 < p ∧ p ≤ 908 + (908).sqrt + 3 + 3 * (2 * (908).sqrt + 3).sqrt := by
  refine ⟨911, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (908).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (908).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (908)])
  omega
private theorem exists_909 : ∃ p : ℕ, p.Prime ∧ 909 < p ∧ p ≤ 909 + (909).sqrt + 3 + 3 * (2 * (909).sqrt + 3).sqrt := by
  refine ⟨911, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (909).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (909).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (909)])
  omega
private theorem exists_910 : ∃ p : ℕ, p.Prime ∧ 910 < p ∧ p ≤ 910 + (910).sqrt + 3 + 3 * (2 * (910).sqrt + 3).sqrt := by
  refine ⟨911, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (910).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (910).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (910)])
  omega
private theorem exists_911 : ∃ p : ℕ, p.Prime ∧ 911 < p ∧ p ≤ 911 + (911).sqrt + 3 + 3 * (2 * (911).sqrt + 3).sqrt := by
  refine ⟨919, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (911).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (911).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (911)])
  omega
private theorem exists_912 : ∃ p : ℕ, p.Prime ∧ 912 < p ∧ p ≤ 912 + (912).sqrt + 3 + 3 * (2 * (912).sqrt + 3).sqrt := by
  refine ⟨919, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (912).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (912).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (912)])
  omega
private theorem exists_913 : ∃ p : ℕ, p.Prime ∧ 913 < p ∧ p ≤ 913 + (913).sqrt + 3 + 3 * (2 * (913).sqrt + 3).sqrt := by
  refine ⟨919, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (913).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (913).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (913)])
  omega
private theorem exists_914 : ∃ p : ℕ, p.Prime ∧ 914 < p ∧ p ≤ 914 + (914).sqrt + 3 + 3 * (2 * (914).sqrt + 3).sqrt := by
  refine ⟨919, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (914).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (914).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (914)])
  omega
private theorem exists_915 : ∃ p : ℕ, p.Prime ∧ 915 < p ∧ p ≤ 915 + (915).sqrt + 3 + 3 * (2 * (915).sqrt + 3).sqrt := by
  refine ⟨919, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (915).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (915).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (915)])
  omega
private theorem exists_916 : ∃ p : ℕ, p.Prime ∧ 916 < p ∧ p ≤ 916 + (916).sqrt + 3 + 3 * (2 * (916).sqrt + 3).sqrt := by
  refine ⟨919, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (916).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (916).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (916)])
  omega
private theorem exists_917 : ∃ p : ℕ, p.Prime ∧ 917 < p ∧ p ≤ 917 + (917).sqrt + 3 + 3 * (2 * (917).sqrt + 3).sqrt := by
  refine ⟨919, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (917).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (917).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (917)])
  omega
private theorem exists_918 : ∃ p : ℕ, p.Prime ∧ 918 < p ∧ p ≤ 918 + (918).sqrt + 3 + 3 * (2 * (918).sqrt + 3).sqrt := by
  refine ⟨919, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (918).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (918).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (918)])
  omega
private theorem exists_919 : ∃ p : ℕ, p.Prime ∧ 919 < p ∧ p ≤ 919 + (919).sqrt + 3 + 3 * (2 * (919).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (919).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (919).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (919)])
  omega
private theorem exists_920 : ∃ p : ℕ, p.Prime ∧ 920 < p ∧ p ≤ 920 + (920).sqrt + 3 + 3 * (2 * (920).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (920).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (920).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (920)])
  omega
private theorem exists_921 : ∃ p : ℕ, p.Prime ∧ 921 < p ∧ p ≤ 921 + (921).sqrt + 3 + 3 * (2 * (921).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (921).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (921).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (921)])
  omega
private theorem exists_922 : ∃ p : ℕ, p.Prime ∧ 922 < p ∧ p ≤ 922 + (922).sqrt + 3 + 3 * (2 * (922).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (922).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (922).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (922)])
  omega
private theorem exists_923 : ∃ p : ℕ, p.Prime ∧ 923 < p ∧ p ≤ 923 + (923).sqrt + 3 + 3 * (2 * (923).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (923).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (923).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (923)])
  omega
private theorem exists_924 : ∃ p : ℕ, p.Prime ∧ 924 < p ∧ p ≤ 924 + (924).sqrt + 3 + 3 * (2 * (924).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (924).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (924).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (924)])
  omega
private theorem exists_925 : ∃ p : ℕ, p.Prime ∧ 925 < p ∧ p ≤ 925 + (925).sqrt + 3 + 3 * (2 * (925).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (925).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (925).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (925)])
  omega
private theorem exists_926 : ∃ p : ℕ, p.Prime ∧ 926 < p ∧ p ≤ 926 + (926).sqrt + 3 + 3 * (2 * (926).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (926).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (926).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (926)])
  omega
private theorem exists_927 : ∃ p : ℕ, p.Prime ∧ 927 < p ∧ p ≤ 927 + (927).sqrt + 3 + 3 * (2 * (927).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (927).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (927).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (927)])
  omega
private theorem exists_928 : ∃ p : ℕ, p.Prime ∧ 928 < p ∧ p ≤ 928 + (928).sqrt + 3 + 3 * (2 * (928).sqrt + 3).sqrt := by
  refine ⟨929, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (928).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (928).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (928)])
  omega
private theorem exists_929 : ∃ p : ℕ, p.Prime ∧ 929 < p ∧ p ≤ 929 + (929).sqrt + 3 + 3 * (2 * (929).sqrt + 3).sqrt := by
  refine ⟨937, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (929).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (929).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (929)])
  omega
private theorem exists_930 : ∃ p : ℕ, p.Prime ∧ 930 < p ∧ p ≤ 930 + (930).sqrt + 3 + 3 * (2 * (930).sqrt + 3).sqrt := by
  refine ⟨937, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (930).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (930).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (930)])
  omega
private theorem exists_931 : ∃ p : ℕ, p.Prime ∧ 931 < p ∧ p ≤ 931 + (931).sqrt + 3 + 3 * (2 * (931).sqrt + 3).sqrt := by
  refine ⟨937, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (931).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (931).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (931)])
  omega
private theorem exists_932 : ∃ p : ℕ, p.Prime ∧ 932 < p ∧ p ≤ 932 + (932).sqrt + 3 + 3 * (2 * (932).sqrt + 3).sqrt := by
  refine ⟨937, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (932).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (932).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (932)])
  omega
private theorem exists_933 : ∃ p : ℕ, p.Prime ∧ 933 < p ∧ p ≤ 933 + (933).sqrt + 3 + 3 * (2 * (933).sqrt + 3).sqrt := by
  refine ⟨937, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (933).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (933).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (933)])
  omega
private theorem exists_934 : ∃ p : ℕ, p.Prime ∧ 934 < p ∧ p ≤ 934 + (934).sqrt + 3 + 3 * (2 * (934).sqrt + 3).sqrt := by
  refine ⟨937, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (934).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (934).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (934)])
  omega
private theorem exists_935 : ∃ p : ℕ, p.Prime ∧ 935 < p ∧ p ≤ 935 + (935).sqrt + 3 + 3 * (2 * (935).sqrt + 3).sqrt := by
  refine ⟨937, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (935).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (935).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (935)])
  omega
private theorem exists_936 : ∃ p : ℕ, p.Prime ∧ 936 < p ∧ p ≤ 936 + (936).sqrt + 3 + 3 * (2 * (936).sqrt + 3).sqrt := by
  refine ⟨937, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (936).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (936).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (936)])
  omega
private theorem exists_937 : ∃ p : ℕ, p.Prime ∧ 937 < p ∧ p ≤ 937 + (937).sqrt + 3 + 3 * (2 * (937).sqrt + 3).sqrt := by
  refine ⟨941, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (937).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (937).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (937)])
  omega
private theorem exists_938 : ∃ p : ℕ, p.Prime ∧ 938 < p ∧ p ≤ 938 + (938).sqrt + 3 + 3 * (2 * (938).sqrt + 3).sqrt := by
  refine ⟨941, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (938).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (938).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (938)])
  omega
private theorem exists_939 : ∃ p : ℕ, p.Prime ∧ 939 < p ∧ p ≤ 939 + (939).sqrt + 3 + 3 * (2 * (939).sqrt + 3).sqrt := by
  refine ⟨941, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (939).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (939).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (939)])
  omega
private theorem exists_940 : ∃ p : ℕ, p.Prime ∧ 940 < p ∧ p ≤ 940 + (940).sqrt + 3 + 3 * (2 * (940).sqrt + 3).sqrt := by
  refine ⟨941, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (940).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (940).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (940)])
  omega
private theorem exists_941 : ∃ p : ℕ, p.Prime ∧ 941 < p ∧ p ≤ 941 + (941).sqrt + 3 + 3 * (2 * (941).sqrt + 3).sqrt := by
  refine ⟨947, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (941).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (941).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (941)])
  omega
private theorem exists_942 : ∃ p : ℕ, p.Prime ∧ 942 < p ∧ p ≤ 942 + (942).sqrt + 3 + 3 * (2 * (942).sqrt + 3).sqrt := by
  refine ⟨947, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (942).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (942).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (942)])
  omega
private theorem exists_943 : ∃ p : ℕ, p.Prime ∧ 943 < p ∧ p ≤ 943 + (943).sqrt + 3 + 3 * (2 * (943).sqrt + 3).sqrt := by
  refine ⟨947, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (943).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (943).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (943)])
  omega
private theorem exists_944 : ∃ p : ℕ, p.Prime ∧ 944 < p ∧ p ≤ 944 + (944).sqrt + 3 + 3 * (2 * (944).sqrt + 3).sqrt := by
  refine ⟨947, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (944).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (944).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (944)])
  omega
private theorem exists_945 : ∃ p : ℕ, p.Prime ∧ 945 < p ∧ p ≤ 945 + (945).sqrt + 3 + 3 * (2 * (945).sqrt + 3).sqrt := by
  refine ⟨947, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (945).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (945).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (945)])
  omega
private theorem exists_946 : ∃ p : ℕ, p.Prime ∧ 946 < p ∧ p ≤ 946 + (946).sqrt + 3 + 3 * (2 * (946).sqrt + 3).sqrt := by
  refine ⟨947, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (946).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (946).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (946)])
  omega
private theorem exists_947 : ∃ p : ℕ, p.Prime ∧ 947 < p ∧ p ≤ 947 + (947).sqrt + 3 + 3 * (2 * (947).sqrt + 3).sqrt := by
  refine ⟨953, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (947).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (947).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (947)])
  omega
private theorem exists_948 : ∃ p : ℕ, p.Prime ∧ 948 < p ∧ p ≤ 948 + (948).sqrt + 3 + 3 * (2 * (948).sqrt + 3).sqrt := by
  refine ⟨953, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (948).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (948).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (948)])
  omega
private theorem exists_949 : ∃ p : ℕ, p.Prime ∧ 949 < p ∧ p ≤ 949 + (949).sqrt + 3 + 3 * (2 * (949).sqrt + 3).sqrt := by
  refine ⟨953, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (949).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (949).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (949)])
  omega
private theorem exists_950 : ∃ p : ℕ, p.Prime ∧ 950 < p ∧ p ≤ 950 + (950).sqrt + 3 + 3 * (2 * (950).sqrt + 3).sqrt := by
  refine ⟨953, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (950).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (950).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (950)])
  omega

private theorem block_801_825 (x : ℕ) (hlo : 801 ≤ x) (hhi : x ≤ 825) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_826_850 (x : ℕ) (hlo : 826 ≤ x) (hhi : x ≤ 850) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_851_875 (x : ℕ) (hlo : 851 ≤ x) (hhi : x ≤ 875) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_876_900 (x : ℕ) (hlo : 876 ≤ x) (hhi : x ≤ 900) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_901_925 (x : ℕ) (hlo : 901 ≤ x) (hhi : x ≤ 925) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_926_950 (x : ℕ) (hlo : 926 ≤ x) (hhi : x ≤ 950) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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

private theorem of_range (x : ℕ) (hlo : 801 ≤ x) (hN : x ≤ 950) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  rcases Nat.lt_or_ge x 826 with h826 | h826
  · exact block_801_825 x hlo (Nat.lt_succ_iff.mp h826)
  rcases Nat.lt_or_ge x 851 with h851 | h851
  · exact block_826_850 x h826 (Nat.lt_succ_iff.mp h851)
  rcases Nat.lt_or_ge x 876 with h876 | h876
  · exact block_851_875 x h851 (Nat.lt_succ_iff.mp h876)
  rcases Nat.lt_or_ge x 901 with h901 | h901
  · exact block_876_900 x h876 (Nat.lt_succ_iff.mp h901)
  rcases Nat.lt_or_ge x 926 with h926 | h926
  · exact block_901_925 x h901 (Nat.lt_succ_iff.mp h926)
  exact block_926_950 x h926 hN

def H1 : Prop := ∀ x : ℕ, 800 < x → x ≤ 950 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt

def H2 : Prop := ∀ x : ℕ, 950 < x → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt

theorem H1_holds : H1 := by
  intro x hlo hhi
  have hl : 801 ≤ x := by omega
  exact of_range x hl hhi

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 950
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
