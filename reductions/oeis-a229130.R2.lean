import OMAStatements.S_oeis_a229130
import Mathlib

namespace OMA.R_oeis_a229130_R2

/-- Direct witnesses for all exceptional seeds left by the prime-prefix test. -/
def H1 : Prop :=
  let path := fun n : ℕ => ∃ f : Equiv.Perm (Fin (n+1)),
    f 0 = 0 ∧ f (Fin.last n) = Fin.last n ∧ ∀ i,
    Nat.Coprime ((f i).val^2+(f (i+1)).val) (n-1) ∧
    Nat.Coprime ((f i).val^2+(f (i+1)).val) (n+1)
  ∀ n ∈ ([1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 49, 50, 51, 53, 54, 55, 56, 59, 61, 62, 64, 65, 66, 67, 69, 71, 74, 76, 77, 79, 83, 85, 86, 89, 91, 92, 94, 99, 101, 103, 104, 106, 109, 111, 113, 116, 118, 119, 121, 125, 131, 134, 139, 141, 146, 149, 151, 154, 155, 161, 164, 166, 169, 176, 179, 181, 188, 191, 194, 196, 197, 199, 209, 211, 221, 229, 239, 241, 246, 251, 254, 259, 265, 271, 274, 281, 286, 307, 309, 311, 316, 329, 331, 341, 349, 351, 356, 379, 386, 389, 391, 419, 421, 428, 439, 449, 454, 461, 469, 491, 496, 526, 559, 571, 631, 659, 664, 671, 701, 727, 769, 781, 881, 911, 1079, 1091, 1121, 1156, 1189, 1231, 1301, 1429, 1574, 1616, 2276, 2311, 2729, 3191, 3431, 3739, 4369, 5851] : List ℕ), path n

/-- For small indices outside the seed list, a smaller residue template exists
with sufficient room to join its chains. -/
def H2 : Prop :=
  let eligible := fun n : ℕ => 1 ≤ n ∧ n ≠ 2 ∧ n ≠ 5 ∧ n ≠ 11
  let liftAt := fun n m M : ℕ =>
    let T := ((n-1)*(n+1)).primeFactors.filter (fun p => ¬ p ∣ M)
    eligible m ∧ m<n ∧ 0<M ∧ Squarefree M ∧ M ∣ (n-1)*(n+1) ∧
    m%M = n%M ∧ m<4*M ∧ 3*(∑ p ∈ T, (n/(M*p)+1))+6 < (n-m)/M
  ∀ n, eligible n → n < 2^23 → n ∉ ([1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 49, 50, 51, 53, 54, 55, 56, 59, 61, 62, 64, 65, 66, 67, 69, 71, 74, 76, 77, 79, 83, 85, 86, 89, 91, 92, 94, 99, 101, 103, 104, 106, 109, 111, 113, 116, 118, 119, 121, 125, 131, 134, 139, 141, 146, 149, 151, 154, 155, 161, 164, 166, 169, 176, 179, 181, 188, 191, 194, 196, 197, 199, 209, 211, 221, 229, 239, 241, 246, 251, 254, 259, 265, 271, 274, 281, 286, 307, 309, 311, 316, 329, 331, 341, 349, 351, 356, 379, 386, 389, 391, 419, 421, 428, 439, 449, 454, 461, 469, 491, 496, 526, 559, 571, 631, 659, 664, 671, 701, 727, 769, 781, 881, 911, 1079, 1091, 1121, 1156, 1189, 1231, 1301, 1429, 1574, 1616, 2276, 2311, 2729, 3191, 3431, 3739, 4369, 5851] : List ℕ) → ∃ m M, liftAt n m M

/-- Existence of a prime-budget certificate above the finite replay. -/
def H3 : Prop :=
  let eligible := fun n : ℕ => 1 ≤ n ∧ n ≠ 2 ∧ n ≠ 5 ∧ n ≠ 11
  let liftAt := fun n m M : ℕ =>
    let T := ((n-1)*(n+1)).primeFactors.filter (fun p => ¬ p ∣ M)
    eligible m ∧ m<n ∧ 0<M ∧ Squarefree M ∧ M ∣ (n-1)*(n+1) ∧
    m%M = n%M ∧ m<4*M ∧ 3*(∑ p ∈ T, (n/(M*p)+1))+6 < (n-m)/M
  ∀ n, 2^23 ≤ n → eligible n → ∃ m M, liftAt n m M

/-- The chain-matching lift promotes a path at m to an endpoint-fixed path at n. -/
def H4 : Prop :=
  let eligible := fun n : ℕ => 1 ≤ n ∧ n ≠ 2 ∧ n ≠ 5 ∧ n ≠ 11
  let liftAt := fun n m M : ℕ =>
    let T := ((n-1)*(n+1)).primeFactors.filter (fun p => ¬ p ∣ M)
    eligible m ∧ m<n ∧ 0<M ∧ Squarefree M ∧ M ∣ (n-1)*(n+1) ∧
    m%M = n%M ∧ m<4*M ∧ 3*(∑ p ∈ T, (n/(M*p)+1))+6 < (n-m)/M
  let path := fun n : ℕ => ∃ f : Equiv.Perm (Fin (n+1)),
    f 0 = 0 ∧ f (Fin.last n) = Fin.last n ∧ ∀ i,
    Nat.Coprime ((f i).val^2+(f (i+1)).val) (n-1) ∧
    Nat.Coprime ((f i).val^2+(f (i+1)).val) (n+1)
  ∀ n m M, liftAt n m M → path m → path n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a229130.main := by
  intro seed low high lift
  let eligible := fun n : ℕ => 1 ≤ n ∧ n ≠ 2 ∧ n ≠ 5 ∧ n ≠ 11
  let path := fun n : ℕ => ∃ f : Equiv.Perm (Fin (n+1)),
    f 0 = 0 ∧ f (Fin.last n) = Fin.last n ∧ ∀ i,
    Nat.Coprime ((f i).val^2+(f (i+1)).val) (n-1) ∧
    Nat.Coprime ((f i).val^2+(f (i+1)).val) (n+1)
  let liftAt := fun n m M : ℕ =>
    let T := ((n-1)*(n+1)).primeFactors.filter (fun p => ¬ p ∣ M)
    eligible m ∧ m<n ∧ 0<M ∧ Squarefree M ∧ M ∣ (n-1)*(n+1) ∧
    m%M = n%M ∧ m<4*M ∧ 3*(∑ p ∈ T, (n/(M*p)+1))+6 < (n-m)/M
  let seeds : List ℕ := [1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 49, 50, 51, 53, 54, 55, 56, 59, 61, 62, 64, 65, 66, 67, 69, 71, 74, 76, 77, 79, 83, 85, 86, 89, 91, 92, 94, 99, 101, 103, 104, 106, 109, 111, 113, 116, 118, 119, 121, 125, 131, 134, 139, 141, 146, 149, 151, 154, 155, 161, 164, 166, 169, 176, 179, 181, 188, 191, 194, 196, 197, 199, 209, 211, 221, 229, 239, 241, 246, 251, 254, 259, 265, 271, 274, 281, 286, 307, 309, 311, 316, 329, 331, 341, 349, 351, 356, 379, 386, 389, 391, 419, 421, 428, 439, 449, 454, 461, 469, 491, 496, 526, 559, 571, 631, 659, 664, 671, 701, 727, 769, 781, 881, 911, 1079, 1091, 1121, 1156, 1189, 1231, 1301, 1429, 1574, 1616, 2276, 2311, 2729, 3191, 3431, 3739, 4369, 5851]
  have all (n : ℕ) : eligible n → path n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hseed : n ∈ seeds
      · exact seed n hseed
      have cert : ∃ m M, liftAt n m M := by
        by_cases hsmall : n < 2^23
        · exact low n hn hsmall hseed
        · exact high n (by omega) hn
      obtain ⟨m, M, step⟩ := cert
      exact lift n m M step (ih m step.2.1 step.1)
  exact fun n h h2 h5 h11 => all n ⟨h,h2,h5,h11⟩

end OMA.R_oeis_a229130_R2
