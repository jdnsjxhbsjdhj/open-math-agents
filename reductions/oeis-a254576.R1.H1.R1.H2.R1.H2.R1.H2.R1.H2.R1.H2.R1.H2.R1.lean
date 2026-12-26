import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n ≠ 0 → Squarefree n → n%96=95 → ¬3 ∣ n → ¬5 ∣ n →
    98 ≤ n.primeFactors.card → 13 ∉ n.primeFactors →
    274 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card →
    (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q%r ≠ 1) →
    (∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1) →
    3*2^n.primeFactors.card ∣ n+1 →
    n+1 ≠ 3*n.totient

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≠ 0 → Squarefree n → n%96=95 → ¬3 ∣ n → ¬5 ∣ n →
    98 ≤ n.primeFactors.card → 13 ∉ n.primeFactors →
    274 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card →
    (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q%r ≠ 1) →
    (∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1) →
    3*2^n.primeFactors.card ∣ n+1 →
    n+1 ≠ 3*n.totient

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
