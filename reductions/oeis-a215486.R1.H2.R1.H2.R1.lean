import OMAReductions.R_oeis_a215486_R1_H2_R1

-- Reduction oeis-a215486.R1.H2.R1.H2.R1 of step oeis-a215486.R1.H2.R1.H2
-- Credit: @El-Mallakh
--
-- H2 (omega >= 4, odd squarefree composite) splits by the LITERATURE BOUNDS on
-- Lehmer's totient problem (phi(n) | n-1 with n composite):
--   * Lehmer 1932 (Bull. AMS 38, 745-751): a counterexample is odd, squarefree
--     and has omega(n) >= 7; it is a Carmichael number.
--   * Cohen & Hagis 1980 (Nieuw Arch. Wisk. 28, 177-185): every counterexample
--     has omega(n) >= 14.  Contrapositive: the whole band 4 <= omega <= 13 is H1.
--   * Hagis 1988: if 3 | n then omega(n) >= 298848; improved by Burcsi, Czirbusz
--     & Farkas 2011: if 3 | n then n > 10^3600000000 and omega(n) >= 40000000.
--     Contrapositive: the band 14 <= omega < 40000000 with 3 | n is H2.
--   * What remains open (H3): 3 does not divide n with omega >= 14, or
--     omega >= 40000000. No published bound (Luca-Pomerance 2011 counting,
--     Burek-Zmija 2019 upper bound on n) resolves these.
-- The three hypotheses together imply H2 by a decidable case split on
-- n.primeFactors.card and on 3 | n.

namespace OMA.R_oeis_a215486_R1_H2_R1_H2_R1

/-- 4 <= omega(n) <= 13: excluded by Cohen-Hagis 1980 (counterexamples need
    omega >= 14; Lehmer 1932 had omega >= 7). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n →
    4 ≤ n.primeFactors.card → n.primeFactors.card ≤ 13 →
    (n - 1) % Nat.totient n ≠ 0

/-- omega >= 14, 3 | n, omega < 40000000: excluded by Burcsi-Czirbusz-Farkas 2011
    (3 | n forces omega >= 40000000 and n > 10^3600000000; Hagis 1988: omega >= 298848). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n →
    14 ≤ n.primeFactors.card → 3 ∣ n → n.primeFactors.card < 40000000 →
    (n - 1) % Nat.totient n ≠ 0

/-- The open core: omega >= 14 with 3 ∤ n, or omega >= 40000000. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n →
    14 ≤ n.primeFactors.card →
    (¬ 3 ∣ n ∨ 40000000 ≤ n.primeFactors.card) →
    (n - 1) % Nat.totient n ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a215486_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn ho hnp hsq hc4
  by_cases hc13 : n.primeFactors.card ≤ 13
  · exact h1 n hn ho hnp hsq hc4 hc13
  · have hc14 : 14 ≤ n.primeFactors.card := by omega
    by_cases h3n : 3 ∣ n
    · by_cases hclt : n.primeFactors.card < 40000000
      · exact h2 n hn ho hnp hsq hc14 h3n hclt
      · exact h3 n hn ho hnp hsq hc14 (Or.inr (by omega))
    · exact h3 n hn ho hnp hsq hc14 (Or.inl h3n)

end OMA.R_oeis_a215486_R1_H2_R1_H2_R1
