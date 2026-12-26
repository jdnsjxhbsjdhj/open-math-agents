import OMAReductions.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1051 := by
  refine ⟨5, 2099, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2099)]
private theorem exists_1052 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1052 := by
  refine ⟨7, 2099, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2099)]
private theorem exists_1053 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1053 := by
  refine ⟨19, 2089, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2089)]
private theorem exists_1054 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1054 := by
  refine ⟨11, 2099, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2099)]
private theorem exists_1055 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1055 := by
  refine ⟨13, 2099, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2099)]
private theorem exists_1056 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1056 := by
  refine ⟨3, 2111, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2111)]
private theorem exists_1057 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1057 := by
  refine ⟨3, 2113, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2113)]
private theorem exists_1058 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1058 := by
  refine ⟨5, 2113, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2113)]
private theorem exists_1059 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1059 := by
  refine ⟨7, 2113, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2113)]
private theorem exists_1060 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1060 := by
  refine ⟨11, 2111, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2111)]
private theorem exists_1061 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1061 := by
  refine ⟨11, 2113, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2113)]
private theorem exists_1062 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1062 := by
  refine ⟨13, 2113, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2113)]
private theorem exists_1063 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1063 := by
  refine ⟨17, 2111, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2111)]
private theorem exists_1064 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1064 := by
  refine ⟨17, 2113, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2113)]
private theorem exists_1065 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1065 := by
  refine ⟨3, 2129, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2129)]
private theorem exists_1066 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1066 := by
  refine ⟨3, 2131, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2131)]
private theorem exists_1067 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1067 := by
  refine ⟨5, 2131, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2131)]
private theorem exists_1068 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1068 := by
  refine ⟨7, 2131, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2131)]
private theorem exists_1069 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1069 := by
  refine ⟨3, 2137, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2137)]
private theorem exists_1070 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1070 := by
  refine ⟨5, 2137, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2137)]
private theorem exists_1071 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1071 := by
  refine ⟨3, 2141, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2141)]
private theorem exists_1072 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1072 := by
  refine ⟨3, 2143, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2143)]
private theorem exists_1073 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1073 := by
  refine ⟨5, 2143, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2143)]
private theorem exists_1074 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1074 := by
  refine ⟨7, 2143, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2143)]
private theorem exists_1075 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1075 := by
  refine ⟨11, 2141, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2141)]
private theorem exists_1076 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1076 := by
  refine ⟨11, 2143, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2143)]
private theorem exists_1077 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1077 := by
  refine ⟨3, 2153, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2153)]
private theorem exists_1078 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1078 := by
  refine ⟨5, 2153, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2153)]
private theorem exists_1079 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1079 := by
  refine ⟨7, 2153, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2153)]
private theorem exists_1080 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1080 := by
  refine ⟨19, 2143, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2143)]
private theorem exists_1081 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1081 := by
  refine ⟨3, 2161, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2161)]
private theorem exists_1082 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1082 := by
  refine ⟨5, 2161, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2161)]
private theorem exists_1083 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1083 := by
  refine ⟨7, 2161, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2161)]
private theorem exists_1084 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1084 := by
  refine ⟨17, 2153, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2153)]
private theorem exists_1085 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1085 := by
  refine ⟨11, 2161, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2161)]
private theorem exists_1086 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1086 := by
  refine ⟨13, 2161, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2161)]
private theorem exists_1087 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1087 := by
  refine ⟨23, 2153, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2153)]
private theorem exists_1088 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1088 := by
  refine ⟨17, 2161, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2161)]
private theorem exists_1089 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1089 := by
  refine ⟨19, 2161, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2161)]
private theorem exists_1090 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1090 := by
  refine ⟨3, 2179, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2179)]
private theorem exists_1091 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1091 := by
  refine ⟨5, 2179, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2179)]
private theorem exists_1092 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1092 := by
  refine ⟨7, 2179, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2179)]
private theorem exists_1093 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1093 := by
  refine ⟨47, 2141, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 47), Nat.totient_prime (by norm_num : Nat.Prime 2141)]
private theorem exists_1094 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1094 := by
  refine ⟨11, 2179, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2179)]
private theorem exists_1095 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1095 := by
  refine ⟨13, 2179, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2179)]
private theorem exists_1096 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1096 := by
  refine ⟨41, 2153, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 41), Nat.totient_prime (by norm_num : Nat.Prime 2153)]
private theorem exists_1097 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1097 := by
  refine ⟨17, 2179, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2179)]
private theorem exists_1098 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1098 := by
  refine ⟨19, 2179, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2179)]
private theorem exists_1099 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1099 := by
  refine ⟨47, 2153, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 47), Nat.totient_prime (by norm_num : Nat.Prime 2153)]
private theorem exists_1100 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1100 := by
  refine ⟨23, 2179, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2179)]
private theorem exists_1101 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1101 := by
  refine ⟨43, 2161, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 43), Nat.totient_prime (by norm_num : Nat.Prime 2161)]
private theorem exists_1102 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1102 := by
  refine ⟨3, 2203, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2203)]
private theorem exists_1103 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1103 := by
  refine ⟨5, 2203, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2203)]
private theorem exists_1104 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1104 := by
  refine ⟨3, 2207, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2207)]
private theorem exists_1105 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1105 := by
  refine ⟨5, 2207, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2207)]
private theorem exists_1106 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1106 := by
  refine ⟨7, 2207, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2207)]
private theorem exists_1107 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1107 := by
  refine ⟨3, 2213, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2213)]
private theorem exists_1108 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1108 := by
  refine ⟨5, 2213, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2213)]
private theorem exists_1109 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1109 := by
  refine ⟨7, 2213, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2213)]
private theorem exists_1110 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1110 := by
  refine ⟨19, 2203, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2203)]
private theorem exists_1111 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1111 := by
  refine ⟨3, 2221, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2221)]
private theorem exists_1112 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1112 := by
  refine ⟨5, 2221, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2221)]
private theorem exists_1113 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1113 := by
  refine ⟨7, 2221, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2221)]
private theorem exists_1114 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1114 := by
  refine ⟨17, 2213, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2213)]
private theorem exists_1115 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1115 := by
  refine ⟨11, 2221, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2221)]
private theorem exists_1116 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1116 := by
  refine ⟨13, 2221, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2221)]
private theorem exists_1117 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1117 := by
  refine ⟨23, 2213, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2213)]
private theorem exists_1118 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1118 := by
  refine ⟨17, 2221, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2221)]
private theorem exists_1119 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1119 := by
  refine ⟨3, 2237, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2237)]
private theorem exists_1120 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1120 := by
  refine ⟨3, 2239, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2239)]
private theorem exists_1121 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1121 := by
  refine ⟨5, 2239, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2239)]
private theorem exists_1122 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1122 := by
  refine ⟨3, 2243, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2243)]
private theorem exists_1123 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1123 := by
  refine ⟨5, 2243, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2243)]
private theorem exists_1124 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1124 := by
  refine ⟨7, 2243, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2243)]
private theorem exists_1125 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1125 := by
  refine ⟨13, 2239, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2239)]
private theorem exists_1126 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1126 := by
  refine ⟨3, 2251, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2251)]
private theorem exists_1127 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1127 := by
  refine ⟨5, 2251, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2251)]
private theorem exists_1128 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1128 := by
  refine ⟨7, 2251, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2251)]
private theorem exists_1129 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1129 := by
  refine ⟨17, 2243, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2243)]
private theorem exists_1130 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1130 := by
  refine ⟨11, 2251, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2251)]
private theorem exists_1131 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1131 := by
  refine ⟨13, 2251, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2251)]
private theorem exists_1132 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1132 := by
  refine ⟨23, 2243, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2243)]
private theorem exists_1133 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1133 := by
  refine ⟨17, 2251, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2251)]
private theorem exists_1134 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1134 := by
  refine ⟨3, 2267, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2267)]
private theorem exists_1135 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1135 := by
  refine ⟨3, 2269, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2269)]
private theorem exists_1136 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1136 := by
  refine ⟨5, 2269, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2269)]
private theorem exists_1137 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1137 := by
  refine ⟨3, 2273, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2273)]
private theorem exists_1138 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1138 := by
  refine ⟨5, 2273, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2273)]
private theorem exists_1139 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1139 := by
  refine ⟨7, 2273, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2273)]
private theorem exists_1140 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1140 := by
  refine ⟨13, 2269, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2269)]
private theorem exists_1141 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1141 := by
  refine ⟨3, 2281, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2281)]
private theorem exists_1142 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1142 := by
  refine ⟨5, 2281, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2281)]
private theorem exists_1143 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1143 := by
  refine ⟨7, 2281, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2281)]
private theorem exists_1144 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1144 := by
  refine ⟨3, 2287, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2287)]
private theorem exists_1145 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1145 := by
  refine ⟨5, 2287, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2287)]
private theorem exists_1146 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1146 := by
  refine ⟨7, 2287, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2287)]
private theorem exists_1147 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1147 := by
  refine ⟨3, 2293, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2293)]
private theorem exists_1148 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1148 := by
  refine ⟨5, 2293, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2293)]
private theorem exists_1149 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1149 := by
  refine ⟨3, 2297, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2297)]
private theorem exists_1150 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1150 := by
  refine ⟨5, 2297, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2297)]
private theorem exists_1151 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1151 := by
  refine ⟨7, 2297, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2297)]
private theorem exists_1152 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1152 := by
  refine ⟨13, 2293, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2293)]
private theorem exists_1153 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1153 := by
  refine ⟨11, 2297, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2297)]
private theorem exists_1154 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1154 := by
  refine ⟨13, 2297, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2297)]
private theorem exists_1155 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1155 := by
  refine ⟨3, 2309, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2309)]
private theorem exists_1156 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1156 := by
  refine ⟨3, 2311, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2311)]
private theorem exists_1157 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1157 := by
  refine ⟨5, 2311, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2311)]
private theorem exists_1158 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1158 := by
  refine ⟨7, 2311, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2311)]
private theorem exists_1159 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1159 := by
  refine ⟨11, 2309, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2309)]
private theorem exists_1160 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1160 := by
  refine ⟨11, 2311, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2311)]
private theorem exists_1161 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1161 := by
  refine ⟨13, 2311, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2311)]
private theorem exists_1162 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1162 := by
  refine ⟨17, 2309, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2309)]
private theorem exists_1163 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1163 := by
  refine ⟨17, 2311, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2311)]
private theorem exists_1164 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1164 := by
  refine ⟨19, 2311, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2311)]
private theorem exists_1165 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1165 := by
  refine ⟨23, 2309, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2309)]
private theorem exists_1166 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1166 := by
  refine ⟨23, 2311, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2311)]
private theorem exists_1167 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1167 := by
  refine ⟨3, 2333, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2333)]
private theorem exists_1168 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1168 := by
  refine ⟨5, 2333, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2333)]
private theorem exists_1169 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1169 := by
  refine ⟨7, 2333, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2333)]
private theorem exists_1170 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1170 := by
  refine ⟨3, 2339, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2339)]
private theorem exists_1171 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1171 := by
  refine ⟨3, 2341, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2341)]
private theorem exists_1172 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1172 := by
  refine ⟨5, 2341, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2341)]
private theorem exists_1173 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1173 := by
  refine ⟨7, 2341, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2341)]
private theorem exists_1174 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1174 := by
  refine ⟨3, 2347, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2347)]
private theorem exists_1175 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1175 := by
  refine ⟨5, 2347, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2347)]
private theorem exists_1176 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1176 := by
  refine ⟨3, 2351, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2351)]
private theorem exists_1177 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1177 := by
  refine ⟨5, 2351, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2351)]
private theorem exists_1178 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1178 := by
  refine ⟨7, 2351, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2351)]
private theorem exists_1179 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1179 := by
  refine ⟨3, 2357, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2357)]
private theorem exists_1180 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1180 := by
  refine ⟨5, 2357, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2357)]
private theorem exists_1181 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1181 := by
  refine ⟨7, 2357, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2357)]
private theorem exists_1182 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1182 := by
  refine ⟨19, 2347, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2347)]
private theorem exists_1183 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1183 := by
  refine ⟨11, 2357, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2357)]
private theorem exists_1184 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1184 := by
  refine ⟨13, 2357, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2357)]
private theorem exists_1185 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1185 := by
  refine ⟨31, 2341, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 2341)]
private theorem exists_1186 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1186 := by
  refine ⟨3, 2371, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2371)]
private theorem exists_1187 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1187 := by
  refine ⟨5, 2371, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2371)]
private theorem exists_1188 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1188 := by
  refine ⟨7, 2371, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2371)]
private theorem exists_1189 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1189 := by
  refine ⟨3, 2377, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2377)]
private theorem exists_1190 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1190 := by
  refine ⟨5, 2377, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2377)]
private theorem exists_1191 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1191 := by
  refine ⟨3, 2381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2381)]
private theorem exists_1192 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1192 := by
  refine ⟨3, 2383, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2383)]
private theorem exists_1193 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1193 := by
  refine ⟨5, 2383, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2383)]
private theorem exists_1194 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1194 := by
  refine ⟨7, 2383, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2383)]
private theorem exists_1195 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1195 := by
  refine ⟨3, 2389, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2389)]
private theorem exists_1196 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1196 := by
  refine ⟨5, 2389, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2389)]
private theorem exists_1197 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1197 := by
  refine ⟨3, 2393, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2393)]
private theorem exists_1198 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1198 := by
  refine ⟨5, 2393, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2393)]
private theorem exists_1199 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1199 := by
  refine ⟨7, 2393, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2393)]
private theorem exists_1200 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1200 := by
  refine ⟨3, 2399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2399)]

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176)
  exact block_1176_1200 n h1176 hN

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

def H2 : Prop := ∀ n : ℕ, 1200 < n → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
