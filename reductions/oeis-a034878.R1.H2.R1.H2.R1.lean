import OMAReductions.R_oeis_a034878_R1_H2_R1

namespace OMA.R_oeis_a034878_R1_H2_R1_H2_R1
open OMA.S_oeis_a034878

/-- In the odd case a prime factor of k(k-1) forces a whole factorial to
divide the consecutive product following every prime at most k. -/
def H1 : Prop :=
  ∀ k p q : ℕ, 3 ≤ k → ¬ 2 ∣ k → p.Prime → p ≤ k →
    q.Prime → q ∣ k * (k - 1) → InA034878 k → q.factorial ∣ k.descFactorial (k - p)

/-- The remaining odd case survives the divisibility test at the largest prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ¬ k.Prime → ¬ (k - 1).Prime → ¬ 2 ∣ k →
    (¬ (k - 2).Prime ∨ k % 16 = 1) →
    (∃ q : ℕ, q.Prime ∧ q ∣ k * (k - 1) ∧ 19 < q) →
    (∀ q : ℕ, q.Prime → q ∣ k * (k - 1) →
      q.factorial ∣ k.descFactorial (k - Nat.findGreatest Nat.Prime k)) →
    k ∉ [30625, 31465, 35721, 83521, 162197, 165649] →
    InA034878 k → k = 9

/-- The exceptional sample cases admit a short test for each tail separately. -/
def H3 : Prop := ∀ k ∈ [30625, 31465, 35721, 83521, 162197, 165649], ¬ InA034878 k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a034878_R1_H2_R1.H2 := by
  intro obstruction rest examples k hk hkp hprev hodd hex hlarge hseq
  by_cases hkexception : k ∈ [30625, 31465, 35721, 83521, 162197, 165649]
  · exact (examples k hkexception hseq).elim
  let p := Nat.findGreatest Nat.Prime k
  have hp : p.Prime := Nat.findGreatest_spec (by omega : 2 ≤ k) Nat.prime_two
  exact rest k hk hkp hprev hodd hex hlarge
    (fun q hq hdiv => obstruction k p q hk hodd hp (Nat.findGreatest_le k) hq hdiv hseq) hkexception hseq

end OMA.R_oeis_a034878_R1_H2_R1_H2_R1
