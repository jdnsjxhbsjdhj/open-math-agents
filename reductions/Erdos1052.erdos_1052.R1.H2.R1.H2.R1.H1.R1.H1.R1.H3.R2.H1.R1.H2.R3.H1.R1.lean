import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R3

/-!
Split H1 at r = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → ∃ A : ℕ, ∀ k v n : ℕ, ∀ S : Finset ℕ, (r,k,v) ∈ ([
      (7937,31,3), (11777,23,3), (14081,55,1), (40193,157,2), (46337,181,2),
      (57089,223,2), (60161,235,1), (75521,59,5), (84737,331,3), (98561,77,4),
      (107777,421,2), (110849,433,6), (113921,445,2), (119297,233,3), (129281,505,2),
      (130817,511,3), (138497,541,3), (143873,281,6), (169217,661,3), (176129,43,3),
      (184577,103,5), (193793,757,5), (224513,877,5), (239873,937,2), (240641,235,1),
      (244481,191,2)] : List (ℕ × ℕ × ℕ)) →
    Erdos1052.IsUnitaryPerfect n → (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)) → 4 ≤ S.card → S.card ≤ 20 →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → r ∈ S →
    r ∣ 2^(padicValNat 2 n)+1 → padicValNat 2 n % 128 = 64 →
    ¬3 ∣ padicValNat 2 n → ¬13 ∣ padicValNat 2 n / 64 →
    orderOf (2 : ZMod r) = 128*k → k ∣ padicValNat 2 n / 64 →
    2^v ∣ n.factorization r → 8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1)/(z-2-(N.card : ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^padicValNat 2 n+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (n.factorization z)) →
    (∃ q ∈ S, q % 3 = 2 ∧ q ≠ r ∧ q ≠ 67280421310721 ∧ q ∣ (2^(64*k)+1)/(2^64+1)/r) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → ∃ A : ℕ, ∀ k v n : ℕ, ∀ S : Finset ℕ, (r,k,v) ∈ ([
      (7937,31,3), (11777,23,3), (14081,55,1), (40193,157,2), (46337,181,2),
      (57089,223,2), (60161,235,1), (75521,59,5), (84737,331,3), (98561,77,4),
      (107777,421,2), (110849,433,6), (113921,445,2), (119297,233,3), (129281,505,2),
      (130817,511,3), (138497,541,3), (143873,281,6), (169217,661,3), (176129,43,3),
      (184577,103,5), (193793,757,5), (224513,877,5), (239873,937,2), (240641,235,1),
      (244481,191,2)] : List (ℕ × ℕ × ℕ)) →
    Erdos1052.IsUnitaryPerfect n → (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)) → 4 ≤ S.card → S.card ≤ 20 →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → r ∈ S →
    r ∣ 2^(padicValNat 2 n)+1 → padicValNat 2 n % 128 = 64 →
    ¬3 ∣ padicValNat 2 n → ¬13 ∣ padicValNat 2 n / 64 →
    orderOf (2 : ZMod r) = 128*k → k ∣ padicValNat 2 n / 64 →
    2^v ∣ n.factorization r → 8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1)/(z-2-(N.card : ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^padicValNat 2 n+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (n.factorization z)) →
    (∃ q ∈ S, q % 3 = 2 ∧ q ≠ r ∧ q ≠ 67280421310721 ∧ q ∣ (2^(64*k)+1)/(2^64+1)/r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R3.H1 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R3_H1_R1
