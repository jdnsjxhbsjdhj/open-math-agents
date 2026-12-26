import OMAReductions.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1
open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1
open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1
open OMA.R_arxiv_2604_17847_R1
open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1
open FibonacciRankGap

def H1 : Prop :=
  ∀ q d : ℕ, q ≤ 300 → q.Prime → 53 < q → q%4=1 → Odd d →
    d = rankOfApparition q → pisano q = 4*d → d ∣ q+1 →
    ¬ q ∣ (Nat.fib (pisano q)).totient → ¬ pisano q ∣ 96 →
    99 < d → 4*q < Nat.fib (3*d) →
    (∃ h : ℕ, h.Prime ∧ h ≠ 2 ∧ h ∣ Nat.fib (d*3)/Nat.fib d ∧ ¬ h ≡ 1 [MOD q]) →
    (∀ l < q, l.Prime → l%4=3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
        rankOfApparition p / (rankOfApparition p).gcd d = l ∧
        2*q*((rankOfApparition p).gcd d+1)+1 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
      rankOfApparition p / (rankOfApparition p).gcd d = 3 ∧
      (rankOfApparition p).gcd d < d) →
    ∃ l > q, l.Prime ∧ l%4=3 ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
        rankOfApparition p / (rankOfApparition p).gcd d ≠ l

def H2 : Prop :=
  ∀ q d : ℕ, 300 < q → q.Prime → 53 < q → q%4=1 → Odd d →
    d = rankOfApparition q → pisano q = 4*d → d ∣ q+1 →
    ¬ q ∣ (Nat.fib (pisano q)).totient → ¬ pisano q ∣ 96 →
    99 < d → 4*q < Nat.fib (3*d) →
    (∃ h : ℕ, h.Prime ∧ h ≠ 2 ∧ h ∣ Nat.fib (d*3)/Nat.fib d ∧ ¬ h ≡ 1 [MOD q]) →
    (∀ l < q, l.Prime → l%4=3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
        rankOfApparition p / (rankOfApparition p).gcd d = l ∧
        2*q*((rankOfApparition p).gcd d+1)+1 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
      rankOfApparition p / (rankOfApparition p).gcd d = 3 ∧
      (rankOfApparition p).gcd d < d) →
    ∃ l > q, l.Prime ∧ l%4=3 ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
        rankOfApparition p / (rankOfApparition p).gcd d ≠ l

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 q d
  by_cases hle : q ≤ 300
  · exact h1 q d hle
  · exact h2 q d (by omega)

end OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H1_R1
