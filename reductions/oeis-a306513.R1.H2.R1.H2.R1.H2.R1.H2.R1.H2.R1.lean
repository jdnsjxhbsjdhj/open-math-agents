import OMAReductions.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 901 := by
  refine ⟨3, 1801, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1801)]
private theorem exists_902 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 902 := by
  refine ⟨5, 1801, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1801)]
private theorem exists_903 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 903 := by
  refine ⟨7, 1801, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1801)]
private theorem exists_904 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 904 := by
  refine ⟨23, 1787, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1787)]
private theorem exists_905 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 905 := by
  refine ⟨11, 1801, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1801)]
private theorem exists_906 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 906 := by
  refine ⟨3, 1811, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1811)]
private theorem exists_907 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 907 := by
  refine ⟨5, 1811, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1811)]
private theorem exists_908 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 908 := by
  refine ⟨7, 1811, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1811)]
private theorem exists_909 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 909 := by
  refine ⟨19, 1801, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1801)]
private theorem exists_910 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 910 := by
  refine ⟨11, 1811, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1811)]
private theorem exists_911 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 911 := by
  refine ⟨13, 1811, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1811)]
private theorem exists_912 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 912 := by
  refine ⟨3, 1823, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1823)]
private theorem exists_913 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 913 := by
  refine ⟨5, 1823, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1823)]
private theorem exists_914 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 914 := by
  refine ⟨7, 1823, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1823)]
private theorem exists_915 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 915 := by
  refine ⟨31, 1801, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 1801)]
private theorem exists_916 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 916 := by
  refine ⟨3, 1831, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1831)]
private theorem exists_917 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 917 := by
  refine ⟨5, 1831, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1831)]
private theorem exists_918 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 918 := by
  refine ⟨7, 1831, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1831)]
private theorem exists_919 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 919 := by
  refine ⟨17, 1823, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1823)]
private theorem exists_920 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 920 := by
  refine ⟨11, 1831, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1831)]
private theorem exists_921 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 921 := by
  refine ⟨13, 1831, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1831)]
private theorem exists_922 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 922 := by
  refine ⟨23, 1823, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1823)]
private theorem exists_923 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 923 := by
  refine ⟨17, 1831, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1831)]
private theorem exists_924 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 924 := by
  refine ⟨3, 1847, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1847)]
private theorem exists_925 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 925 := by
  refine ⟨5, 1847, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1847)]
private theorem exists_926 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 926 := by
  refine ⟨7, 1847, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1847)]
private theorem exists_927 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 927 := by
  refine ⟨67, 1789, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 67), Nat.totient_prime (by norm_num : Nat.Prime 1789)]
private theorem exists_928 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 928 := by
  refine ⟨11, 1847, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1847)]
private theorem exists_929 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 929 := by
  refine ⟨13, 1847, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1847)]
private theorem exists_930 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 930 := by
  refine ⟨31, 1831, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 1831)]
private theorem exists_931 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 931 := by
  refine ⟨3, 1861, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1861)]
private theorem exists_932 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 932 := by
  refine ⟨5, 1861, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1861)]
private theorem exists_933 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 933 := by
  refine ⟨7, 1861, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1861)]
private theorem exists_934 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 934 := by
  refine ⟨3, 1867, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1867)]
private theorem exists_935 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 935 := by
  refine ⟨5, 1867, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1867)]
private theorem exists_936 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 936 := by
  refine ⟨3, 1871, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1871)]
private theorem exists_937 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 937 := by
  refine ⟨3, 1873, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1873)]
private theorem exists_938 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 938 := by
  refine ⟨5, 1873, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1873)]
private theorem exists_939 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 939 := by
  refine ⟨3, 1877, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1877)]
private theorem exists_940 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 940 := by
  refine ⟨3, 1879, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1879)]
private theorem exists_941 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 941 := by
  refine ⟨5, 1879, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1879)]
private theorem exists_942 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 942 := by
  refine ⟨7, 1879, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1879)]
private theorem exists_943 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 943 := by
  refine ⟨11, 1877, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1877)]
private theorem exists_944 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 944 := by
  refine ⟨11, 1879, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1879)]
private theorem exists_945 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 945 := by
  refine ⟨3, 1889, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1889)]
private theorem exists_946 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 946 := by
  refine ⟨5, 1889, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1889)]
private theorem exists_947 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 947 := by
  refine ⟨7, 1889, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1889)]
private theorem exists_948 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 948 := by
  refine ⟨19, 1879, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1879)]
private theorem exists_949 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 949 := by
  refine ⟨11, 1889, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1889)]
private theorem exists_950 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 950 := by
  refine ⟨13, 1889, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1889)]
private theorem exists_951 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 951 := by
  refine ⟨3, 1901, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1901)]
private theorem exists_952 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 952 := by
  refine ⟨5, 1901, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1901)]
private theorem exists_953 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 953 := by
  refine ⟨7, 1901, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1901)]
private theorem exists_954 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 954 := by
  refine ⟨3, 1907, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1907)]
private theorem exists_955 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 955 := by
  refine ⟨5, 1907, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1907)]
private theorem exists_956 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 956 := by
  refine ⟨7, 1907, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1907)]
private theorem exists_957 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 957 := by
  refine ⟨3, 1913, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1913)]
private theorem exists_958 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 958 := by
  refine ⟨5, 1913, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1913)]
private theorem exists_959 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 959 := by
  refine ⟨7, 1913, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1913)]
private theorem exists_960 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 960 := by
  refine ⟨43, 1879, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 43), Nat.totient_prime (by norm_num : Nat.Prime 1879)]
private theorem exists_961 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 961 := by
  refine ⟨11, 1913, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1913)]
private theorem exists_962 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 962 := by
  refine ⟨13, 1913, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1913)]
private theorem exists_963 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 963 := by
  refine ⟨61, 1867, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 61), Nat.totient_prime (by norm_num : Nat.Prime 1867)]
private theorem exists_964 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 964 := by
  refine ⟨17, 1913, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1913)]
private theorem exists_965 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 965 := by
  refine ⟨19, 1913, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1913)]
private theorem exists_966 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 966 := by
  refine ⟨3, 1931, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1931)]
private theorem exists_967 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 967 := by
  refine ⟨3, 1933, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1933)]
private theorem exists_968 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 968 := by
  refine ⟨5, 1933, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1933)]
private theorem exists_969 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 969 := by
  refine ⟨7, 1933, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1933)]
private theorem exists_970 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 970 := by
  refine ⟨11, 1931, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1931)]
private theorem exists_971 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 971 := by
  refine ⟨11, 1933, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1933)]
private theorem exists_972 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 972 := by
  refine ⟨13, 1933, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1933)]
private theorem exists_973 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 973 := by
  refine ⟨17, 1931, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1931)]
private theorem exists_974 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 974 := by
  refine ⟨17, 1933, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1933)]
private theorem exists_975 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 975 := by
  refine ⟨3, 1949, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1949)]
private theorem exists_976 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 976 := by
  refine ⟨3, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_977 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 977 := by
  refine ⟨5, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_978 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 978 := by
  refine ⟨7, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_979 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 979 := by
  refine ⟨11, 1949, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1949)]
private theorem exists_980 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 980 := by
  refine ⟨11, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_981 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 981 := by
  refine ⟨13, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_982 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 982 := by
  refine ⟨17, 1949, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1949)]
private theorem exists_983 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 983 := by
  refine ⟨17, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_984 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 984 := by
  refine ⟨19, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_985 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 985 := by
  refine ⟨23, 1949, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1949)]
private theorem exists_986 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 986 := by
  refine ⟨23, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_987 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 987 := by
  refine ⟨3, 1973, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1973)]
private theorem exists_988 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 988 := by
  refine ⟨5, 1973, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1973)]
private theorem exists_989 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 989 := by
  refine ⟨7, 1973, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1973)]
private theorem exists_990 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 990 := by
  refine ⟨3, 1979, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1979)]
private theorem exists_991 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 991 := by
  refine ⟨5, 1979, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1979)]
private theorem exists_992 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 992 := by
  refine ⟨7, 1979, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1979)]
private theorem exists_993 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 993 := by
  refine ⟨37, 1951, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 37), Nat.totient_prime (by norm_num : Nat.Prime 1951)]
private theorem exists_994 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 994 := by
  refine ⟨3, 1987, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1987)]
private theorem exists_995 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 995 := by
  refine ⟨5, 1987, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1987)]
private theorem exists_996 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 996 := by
  refine ⟨7, 1987, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1987)]
private theorem exists_997 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 997 := by
  refine ⟨3, 1993, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1993)]
private theorem exists_998 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 998 := by
  refine ⟨5, 1993, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1993)]
private theorem exists_999 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 999 := by
  refine ⟨3, 1997, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1997)]
private theorem exists_1000 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1000 := by
  refine ⟨3, 1999, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1999)]
private theorem exists_1001 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1001 := by
  refine ⟨5, 1999, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1999)]
private theorem exists_1002 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1002 := by
  refine ⟨3, 2003, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2003)]
private theorem exists_1003 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1003 := by
  refine ⟨5, 2003, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2003)]
private theorem exists_1004 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1004 := by
  refine ⟨7, 2003, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2003)]
private theorem exists_1005 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1005 := by
  refine ⟨13, 1999, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1999)]
private theorem exists_1006 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1006 := by
  refine ⟨3, 2011, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2011)]
private theorem exists_1007 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1007 := by
  refine ⟨5, 2011, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2011)]
private theorem exists_1008 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1008 := by
  refine ⟨7, 2011, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2011)]
private theorem exists_1009 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1009 := by
  refine ⟨3, 2017, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2017)]
private theorem exists_1010 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1010 := by
  refine ⟨5, 2017, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2017)]
private theorem exists_1011 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1011 := by
  refine ⟨7, 2017, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2017)]
private theorem exists_1012 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1012 := by
  refine ⟨23, 2003, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2003)]
private theorem exists_1013 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1013 := by
  refine ⟨11, 2017, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2017)]
private theorem exists_1014 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1014 := by
  refine ⟨3, 2027, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2027)]
private theorem exists_1015 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1015 := by
  refine ⟨3, 2029, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2029)]
private theorem exists_1016 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1016 := by
  refine ⟨5, 2029, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2029)]
private theorem exists_1017 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1017 := by
  refine ⟨7, 2029, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2029)]
private theorem exists_1018 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1018 := by
  refine ⟨11, 2027, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2027)]
private theorem exists_1019 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1019 := by
  refine ⟨11, 2029, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2029)]
private theorem exists_1020 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1020 := by
  refine ⟨3, 2039, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2039)]
private theorem exists_1021 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1021 := by
  refine ⟨5, 2039, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2039)]
private theorem exists_1022 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1022 := by
  refine ⟨7, 2039, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2039)]
private theorem exists_1023 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1023 := by
  refine ⟨19, 2029, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2029)]
private theorem exists_1024 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1024 := by
  refine ⟨11, 2039, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2039)]
private theorem exists_1025 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1025 := by
  refine ⟨13, 2039, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2039)]
private theorem exists_1026 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1026 := by
  refine ⟨37, 2017, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 37), Nat.totient_prime (by norm_num : Nat.Prime 2017)]
private theorem exists_1027 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1027 := by
  refine ⟨3, 2053, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2053)]
private theorem exists_1028 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1028 := by
  refine ⟨5, 2053, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2053)]
private theorem exists_1029 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1029 := by
  refine ⟨7, 2053, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2053)]
private theorem exists_1030 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1030 := by
  refine ⟨23, 2039, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2039)]
private theorem exists_1031 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1031 := by
  refine ⟨11, 2053, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2053)]
private theorem exists_1032 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1032 := by
  refine ⟨3, 2063, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2063)]
private theorem exists_1033 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1033 := by
  refine ⟨5, 2063, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2063)]
private theorem exists_1034 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1034 := by
  refine ⟨7, 2063, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2063)]
private theorem exists_1035 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1035 := by
  refine ⟨3, 2069, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2069)]
private theorem exists_1036 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1036 := by
  refine ⟨5, 2069, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2069)]
private theorem exists_1037 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1037 := by
  refine ⟨7, 2069, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2069)]
private theorem exists_1038 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1038 := by
  refine ⟨61, 2017, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 61), Nat.totient_prime (by norm_num : Nat.Prime 2017)]
private theorem exists_1039 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1039 := by
  refine ⟨11, 2069, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2069)]
private theorem exists_1040 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1040 := by
  refine ⟨13, 2069, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2069)]
private theorem exists_1041 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1041 := by
  refine ⟨3, 2081, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2081)]
private theorem exists_1042 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1042 := by
  refine ⟨3, 2083, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2083)]
private theorem exists_1043 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1043 := by
  refine ⟨5, 2083, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2083)]
private theorem exists_1044 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1044 := by
  refine ⟨3, 2087, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2087)]
private theorem exists_1045 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1045 := by
  refine ⟨3, 2089, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2089)]
private theorem exists_1046 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1046 := by
  refine ⟨5, 2089, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2089)]
private theorem exists_1047 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1047 := by
  refine ⟨7, 2089, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2089)]
private theorem exists_1048 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1048 := by
  refine ⟨11, 2087, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2087)]
private theorem exists_1049 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1049 := by
  refine ⟨11, 2089, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2089)]
private theorem exists_1050 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1050 := by
  refine ⟨3, 2099, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2099)]

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926)
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951)
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976)
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001)
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026)
  exact block_1026_1050 n h1026 hN

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

def H2 : Prop := ∀ n : ℕ, 1050 < n → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
