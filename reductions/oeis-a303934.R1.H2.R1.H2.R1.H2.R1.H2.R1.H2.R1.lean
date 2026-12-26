import OMAReductions.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303934.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (_h1 : 1 < 901) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 901 = p + 2 ^ k + 5 ^ m :=
  ⟨1789, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_902 (_h1 : 1 < 902) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 902 = p + 2 ^ k + 5 ^ m :=
  ⟨1801, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_903 (_h1 : 1 < 903) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 903 = p + 2 ^ k + 5 ^ m :=
  ⟨1801, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_904 (_h1 : 1 < 904) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 904 = p + 2 ^ k + 5 ^ m :=
  ⟨1801, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_905 (_h1 : 1 < 905) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 905 = p + 2 ^ k + 5 ^ m :=
  ⟨1777, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_906 (_h1 : 1 < 906) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 906 = p + 2 ^ k + 5 ^ m :=
  ⟨1747, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_907 (_h1 : 1 < 907) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 907 = p + 2 ^ k + 5 ^ m :=
  ⟨1811, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_908 (_h1 : 1 < 908) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 908 = p + 2 ^ k + 5 ^ m :=
  ⟨1811, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_909 (_h1 : 1 < 909) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 909 = p + 2 ^ k + 5 ^ m :=
  ⟨1801, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_910 (_h1 : 1 < 910) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 910 = p + 2 ^ k + 5 ^ m :=
  ⟨1787, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_911 (_h1 : 1 < 911) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 911 = p + 2 ^ k + 5 ^ m :=
  ⟨1789, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_912 (_h1 : 1 < 912) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 912 = p + 2 ^ k + 5 ^ m :=
  ⟨1759, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_913 (_h1 : 1 < 913) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 913 = p + 2 ^ k + 5 ^ m :=
  ⟨1823, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_914 (_h1 : 1 < 914) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 914 = p + 2 ^ k + 5 ^ m :=
  ⟨1823, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_915 (_h1 : 1 < 915) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 915 = p + 2 ^ k + 5 ^ m :=
  ⟨1823, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_916 (_h1 : 1 < 916) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 916 = p + 2 ^ k + 5 ^ m :=
  ⟨1811, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_917 (_h1 : 1 < 917) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 917 = p + 2 ^ k + 5 ^ m :=
  ⟨1831, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_918 (_h1 : 1 < 918) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 918 = p + 2 ^ k + 5 ^ m :=
  ⟨1831, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_919 (_h1 : 1 < 919) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 919 = p + 2 ^ k + 5 ^ m :=
  ⟨1709, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_920 (_h1 : 1 < 920) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 920 = p + 2 ^ k + 5 ^ m :=
  ⟨1823, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_921 (_h1 : 1 < 921) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 921 = p + 2 ^ k + 5 ^ m :=
  ⟨1777, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_922 (_h1 : 1 < 922) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 922 = p + 2 ^ k + 5 ^ m :=
  ⟨1811, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_923 (_h1 : 1 < 923) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 923 = p + 2 ^ k + 5 ^ m :=
  ⟨1777, 6, 1, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 1 = 69 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩), by norm_num⟩
private theorem exists_924 (_h1 : 1 < 924) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 924 = p + 2 ^ k + 5 ^ m :=
  ⟨1831, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_925 (_h1 : 1 < 925) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 925 = p + 2 ^ k + 5 ^ m :=
  ⟨1847, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_926 (_h1 : 1 < 926) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 926 = p + 2 ^ k + 5 ^ m :=
  ⟨1847, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_927 (_h1 : 1 < 927) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 927 = p + 2 ^ k + 5 ^ m :=
  ⟨1789, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_928 (_h1 : 1 < 928) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 928 = p + 2 ^ k + 5 ^ m :=
  ⟨1823, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_929 (_h1 : 1 < 929) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 929 = p + 2 ^ k + 5 ^ m :=
  ⟨1601, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_930 (_h1 : 1 < 930) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 930 = p + 2 ^ k + 5 ^ m :=
  ⟨1847, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_931 (_h1 : 1 < 931) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 931 = p + 2 ^ k + 5 ^ m :=
  ⟨1733, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_932 (_h1 : 1 < 932) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 932 = p + 2 ^ k + 5 ^ m :=
  ⟨1861, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_933 (_h1 : 1 < 933) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 933 = p + 2 ^ k + 5 ^ m :=
  ⟨1861, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_934 (_h1 : 1 < 934) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 934 = p + 2 ^ k + 5 ^ m :=
  ⟨1861, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_935 (_h1 : 1 < 935) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 935 = p + 2 ^ k + 5 ^ m :=
  ⟨1867, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_936 (_h1 : 1 < 936) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 936 = p + 2 ^ k + 5 ^ m :=
  ⟨1867, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_937 (_h1 : 1 < 937) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 937 = p + 2 ^ k + 5 ^ m :=
  ⟨1871, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_938 (_h1 : 1 < 938) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 938 = p + 2 ^ k + 5 ^ m :=
  ⟨1873, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_939 (_h1 : 1 < 939) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 939 = p + 2 ^ k + 5 ^ m :=
  ⟨1873, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_940 (_h1 : 1 < 940) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 940 = p + 2 ^ k + 5 ^ m :=
  ⟨1877, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_941 (_h1 : 1 < 941) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 941 = p + 2 ^ k + 5 ^ m :=
  ⟨1879, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_942 (_h1 : 1 < 942) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 942 = p + 2 ^ k + 5 ^ m :=
  ⟨1879, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_943 (_h1 : 1 < 943) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 943 = p + 2 ^ k + 5 ^ m :=
  ⟨1879, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_944 (_h1 : 1 < 944) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 944 = p + 2 ^ k + 5 ^ m :=
  ⟨1871, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_945 (_h1 : 1 < 945) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 945 = p + 2 ^ k + 5 ^ m :=
  ⟨1873, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_946 (_h1 : 1 < 946) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 946 = p + 2 ^ k + 5 ^ m :=
  ⟨1889, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_947 (_h1 : 1 < 947) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 947 = p + 2 ^ k + 5 ^ m :=
  ⟨1889, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_948 (_h1 : 1 < 948) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 948 = p + 2 ^ k + 5 ^ m :=
  ⟨1879, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_949 (_h1 : 1 < 949) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 949 = p + 2 ^ k + 5 ^ m :=
  ⟨1877, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_950 (_h1 : 1 < 950) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 950 = p + 2 ^ k + 5 ^ m :=
  ⟨1867, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_951 (_h1 : 1 < 951) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 951 = p + 2 ^ k + 5 ^ m :=
  ⟨1889, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_952 (_h1 : 1 < 952) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 952 = p + 2 ^ k + 5 ^ m :=
  ⟨1901, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_953 (_h1 : 1 < 953) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 953 = p + 2 ^ k + 5 ^ m :=
  ⟨1901, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_954 (_h1 : 1 < 954) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 954 = p + 2 ^ k + 5 ^ m :=
  ⟨1901, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_955 (_h1 : 1 < 955) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 955 = p + 2 ^ k + 5 ^ m :=
  ⟨1907, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_956 (_h1 : 1 < 956) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 956 = p + 2 ^ k + 5 ^ m :=
  ⟨1907, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_957 (_h1 : 1 < 957) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 957 = p + 2 ^ k + 5 ^ m :=
  ⟨1657, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_958 (_h1 : 1 < 958) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 958 = p + 2 ^ k + 5 ^ m :=
  ⟨1913, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_959 (_h1 : 1 < 959) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 959 = p + 2 ^ k + 5 ^ m :=
  ⟨1913, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_960 (_h1 : 1 < 960) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 960 = p + 2 ^ k + 5 ^ m :=
  ⟨1663, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_961 (_h1 : 1 < 961) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 961 = p + 2 ^ k + 5 ^ m :=
  ⟨1889, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_962 (_h1 : 1 < 962) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 962 = p + 2 ^ k + 5 ^ m :=
  ⟨1907, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_963 (_h1 : 1 < 963) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 963 = p + 2 ^ k + 5 ^ m :=
  ⟨1861, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_964 (_h1 : 1 < 964) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 964 = p + 2 ^ k + 5 ^ m :=
  ⟨1907, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_965 (_h1 : 1 < 965) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 965 = p + 2 ^ k + 5 ^ m :=
  ⟨1913, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_966 (_h1 : 1 < 966) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 966 = p + 2 ^ k + 5 ^ m :=
  ⟨1867, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_967 (_h1 : 1 < 967) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 967 = p + 2 ^ k + 5 ^ m :=
  ⟨1931, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_968 (_h1 : 1 < 968) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 968 = p + 2 ^ k + 5 ^ m :=
  ⟨1933, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_969 (_h1 : 1 < 969) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 969 = p + 2 ^ k + 5 ^ m :=
  ⟨1933, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_970 (_h1 : 1 < 970) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 970 = p + 2 ^ k + 5 ^ m :=
  ⟨1907, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_971 (_h1 : 1 < 971) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 971 = p + 2 ^ k + 5 ^ m :=
  ⟨1877, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_972 (_h1 : 1 < 972) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 972 = p + 2 ^ k + 5 ^ m :=
  ⟨1879, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_973 (_h1 : 1 < 973) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 973 = p + 2 ^ k + 5 ^ m :=
  ⟨1913, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_974 (_h1 : 1 < 974) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 974 = p + 2 ^ k + 5 ^ m :=
  ⟨1931, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_975 (_h1 : 1 < 975) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 975 = p + 2 ^ k + 5 ^ m :=
  ⟨1933, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_976 (_h1 : 1 < 976) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 976 = p + 2 ^ k + 5 ^ m :=
  ⟨1949, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_977 (_h1 : 1 < 977) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 977 = p + 2 ^ k + 5 ^ m :=
  ⟨1951, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_978 (_h1 : 1 < 978) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 978 = p + 2 ^ k + 5 ^ m :=
  ⟨1951, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_979 (_h1 : 1 < 979) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 979 = p + 2 ^ k + 5 ^ m :=
  ⟨1951, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_980 (_h1 : 1 < 980) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 980 = p + 2 ^ k + 5 ^ m :=
  ⟨1831, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_981 (_h1 : 1 < 981) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 981 = p + 2 ^ k + 5 ^ m :=
  ⟨1949, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_982 (_h1 : 1 < 982) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 982 = p + 2 ^ k + 5 ^ m :=
  ⟨1931, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_983 (_h1 : 1 < 983) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 983 = p + 2 ^ k + 5 ^ m :=
  ⟨1949, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_984 (_h1 : 1 < 984) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 984 = p + 2 ^ k + 5 ^ m :=
  ⟨1951, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_985 (_h1 : 1 < 985) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 985 = p + 2 ^ k + 5 ^ m :=
  ⟨1949, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_986 (_h1 : 1 < 986) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 986 = p + 2 ^ k + 5 ^ m :=
  ⟨1907, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_987 (_h1 : 1 < 987) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 987 = p + 2 ^ k + 5 ^ m :=
  ⟨1933, 4, 2, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 2 = 41 by norm_num]; exact (by norm_num : Nat.Prime 41).squarefree), by norm_num⟩
private theorem exists_988 (_h1 : 1 < 988) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 988 = p + 2 ^ k + 5 ^ m :=
  ⟨1973, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_989 (_h1 : 1 < 989) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 989 = p + 2 ^ k + 5 ^ m :=
  ⟨1973, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_990 (_h1 : 1 < 990) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 990 = p + 2 ^ k + 5 ^ m :=
  ⟨1723, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_991 (_h1 : 1 < 991) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 991 = p + 2 ^ k + 5 ^ m :=
  ⟨1979, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_992 (_h1 : 1 < 992) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 992 = p + 2 ^ k + 5 ^ m :=
  ⟨1979, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_993 (_h1 : 1 < 993) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 993 = p + 2 ^ k + 5 ^ m :=
  ⟨1979, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_994 (_h1 : 1 < 994) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 994 = p + 2 ^ k + 5 ^ m :=
  ⟨1951, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_995 (_h1 : 1 < 995) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 995 = p + 2 ^ k + 5 ^ m :=
  ⟨1987, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_996 (_h1 : 1 < 996) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 996 = p + 2 ^ k + 5 ^ m :=
  ⟨1987, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_997 (_h1 : 1 < 997) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 997 = p + 2 ^ k + 5 ^ m :=
  ⟨1987, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_998 (_h1 : 1 < 998) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 998 = p + 2 ^ k + 5 ^ m :=
  ⟨1993, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_999 (_h1 : 1 < 999) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 999 = p + 2 ^ k + 5 ^ m :=
  ⟨1993, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1000 (_h1 : 1 < 1000) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1000 = p + 2 ^ k + 5 ^ m :=
  ⟨1997, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1001 (_h1 : 1 < 1001) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1001 = p + 2 ^ k + 5 ^ m :=
  ⟨1999, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1002 (_h1 : 1 < 1002) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1002 = p + 2 ^ k + 5 ^ m :=
  ⟨1999, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1003 (_h1 : 1 < 1003) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1003 = p + 2 ^ k + 5 ^ m :=
  ⟨2003, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1004 (_h1 : 1 < 1004) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1004 = p + 2 ^ k + 5 ^ m :=
  ⟨2003, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1005 (_h1 : 1 < 1005) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1005 = p + 2 ^ k + 5 ^ m :=
  ⟨1993, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1006 (_h1 : 1 < 1006) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1006 = p + 2 ^ k + 5 ^ m :=
  ⟨1979, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1007 (_h1 : 1 < 1007) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1007 = p + 2 ^ k + 5 ^ m :=
  ⟨2011, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1008 (_h1 : 1 < 1008) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1008 = p + 2 ^ k + 5 ^ m :=
  ⟨2011, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1009 (_h1 : 1 < 1009) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1009 = p + 2 ^ k + 5 ^ m :=
  ⟨1889, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1010 (_h1 : 1 < 1010) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1010 = p + 2 ^ k + 5 ^ m :=
  ⟨2017, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1011 (_h1 : 1 < 1011) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1011 = p + 2 ^ k + 5 ^ m :=
  ⟨2017, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1012 (_h1 : 1 < 1012) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1012 = p + 2 ^ k + 5 ^ m :=
  ⟨2017, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1013 (_h1 : 1 < 1013) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1013 = p + 2 ^ k + 5 ^ m :=
  ⟨1993, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1014 (_h1 : 1 < 1014) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1014 = p + 2 ^ k + 5 ^ m :=
  ⟨2011, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1015 (_h1 : 1 < 1015) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1015 = p + 2 ^ k + 5 ^ m :=
  ⟨2027, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1016 (_h1 : 1 < 1016) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1016 = p + 2 ^ k + 5 ^ m :=
  ⟨2029, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1017 (_h1 : 1 < 1017) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1017 = p + 2 ^ k + 5 ^ m :=
  ⟨2029, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1018 (_h1 : 1 < 1018) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1018 = p + 2 ^ k + 5 ^ m :=
  ⟨2003, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1019 (_h1 : 1 < 1019) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1019 = p + 2 ^ k + 5 ^ m :=
  ⟨1973, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1020 (_h1 : 1 < 1020) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1020 = p + 2 ^ k + 5 ^ m :=
  ⟨1783, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1021 (_h1 : 1 < 1021) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1021 = p + 2 ^ k + 5 ^ m :=
  ⟨2039, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1022 (_h1 : 1 < 1022) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1022 = p + 2 ^ k + 5 ^ m :=
  ⟨2039, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1023 (_h1 : 1 < 1023) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1023 = p + 2 ^ k + 5 ^ m :=
  ⟨2029, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1024 (_h1 : 1 < 1024) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1024 = p + 2 ^ k + 5 ^ m :=
  ⟨2027, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_1025 (_h1 : 1 < 1025) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1025 = p + 2 ^ k + 5 ^ m :=
  ⟨2017, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1026 (_h1 : 1 < 1026) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1026 = p + 2 ^ k + 5 ^ m :=
  ⟨1987, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1027 (_h1 : 1 < 1027) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1027 = p + 2 ^ k + 5 ^ m :=
  ⟨5, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1028 (_h1 : 1 < 1028) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1028 = p + 2 ^ k + 5 ^ m :=
  ⟨2053, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1029 (_h1 : 1 < 1029) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1029 = p + 2 ^ k + 5 ^ m :=
  ⟨2053, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1030 (_h1 : 1 < 1030) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1030 = p + 2 ^ k + 5 ^ m :=
  ⟨2027, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1031 (_h1 : 1 < 1031) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1031 = p + 2 ^ k + 5 ^ m :=
  ⟨2029, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1032 (_h1 : 1 < 1032) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1032 = p + 2 ^ k + 5 ^ m :=
  ⟨1999, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1033 (_h1 : 1 < 1033) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1033 = p + 2 ^ k + 5 ^ m :=
  ⟨2063, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1034 (_h1 : 1 < 1034) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1034 = p + 2 ^ k + 5 ^ m :=
  ⟨2063, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1035 (_h1 : 1 < 1035) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1035 = p + 2 ^ k + 5 ^ m :=
  ⟨2053, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1036 (_h1 : 1 < 1036) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1036 = p + 2 ^ k + 5 ^ m :=
  ⟨2069, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1037 (_h1 : 1 < 1037) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1037 = p + 2 ^ k + 5 ^ m :=
  ⟨2069, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1038 (_h1 : 1 < 1038) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1038 = p + 2 ^ k + 5 ^ m :=
  ⟨2011, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1039 (_h1 : 1 < 1039) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1039 = p + 2 ^ k + 5 ^ m :=
  ⟨1949, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1040 (_h1 : 1 < 1040) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1040 = p + 2 ^ k + 5 ^ m :=
  ⟨2063, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1041 (_h1 : 1 < 1041) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1041 = p + 2 ^ k + 5 ^ m :=
  ⟨2017, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1042 (_h1 : 1 < 1042) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1042 = p + 2 ^ k + 5 ^ m :=
  ⟨2081, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1043 (_h1 : 1 < 1043) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1043 = p + 2 ^ k + 5 ^ m :=
  ⟨2083, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1044 (_h1 : 1 < 1044) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1044 = p + 2 ^ k + 5 ^ m :=
  ⟨2083, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1045 (_h1 : 1 < 1045) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1045 = p + 2 ^ k + 5 ^ m :=
  ⟨2087, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1046 (_h1 : 1 < 1046) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1046 = p + 2 ^ k + 5 ^ m :=
  ⟨2089, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1047 (_h1 : 1 < 1047) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1047 = p + 2 ^ k + 5 ^ m :=
  ⟨2089, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1048 (_h1 : 1 < 1048) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1048 = p + 2 ^ k + 5 ^ m :=
  ⟨2063, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1049 (_h1 : 1 < 1049) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1049 = p + 2 ^ k + 5 ^ m :=
  ⟨2081, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1050 (_h1 : 1 < 1050) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1050 = p + 2 ^ k + 5 ^ m :=
  ⟨2083, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  exact block_1026_1050 n h1026 hN h0

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

def H2 : Prop := ∀ n : ℕ, 1050 < n → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
