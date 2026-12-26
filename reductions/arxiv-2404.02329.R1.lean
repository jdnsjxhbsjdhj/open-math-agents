-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2404_02329

/-!
# Arithmetic Progression Split for Fiori's Conjecture 9 (arXiv:2404.02329)

Reduction of `OMA.S_arxiv_2404_02329.main` (Fiori's explicit Linnik-type upper bound
`P(n, a) < 3 φ(n) log(n) log(φ(n))` for all `n > 3` and coprime `a < n`).

We split all valid pairs `(n, a)` (`3 < n`, `a < n`, `Nat.Coprime a n`) into two complementary
regimes:
* `H1`: all coprime residue classes for bounded moduli `4 ≤ n ≤ 100`, together with the infinite
  family across all moduli `n > 3` where at least one of the first three progression terms
  `a`, `a + n`, `a + 2 * n` is prime.
* `H2`: large moduli `100 < n` and coprime residues `a < n` whose first three progression terms
  `a`, `a + n`, `a + 2 * n` are all composite (the genuine open Linnik-type core).
-/

namespace OMA.R_arxiv_2404_02329_R1

/-- Bounded moduli `4 ≤ n ≤ 100` (all coprime residue classes) together with all moduli `n > 3`
and coprime residues `a < n` for which `a`, `a + n`, or `a + 2 * n` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → ∀ a : ℕ, a < n → Nat.Coprime a n →
    (n ≤ 100 ∨ a.Prime ∨ (a + n).Prime ∨ (a + 2 * n).Prime) →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧
      (p : ℝ) < 3 * (n.totient : ℝ) * Real.log n * Real.log (n.totient : ℝ)

/-- Large moduli `100 < n` and coprime residues `a < n` for which `a`, `a + n`, and `a + 2 * n`
are all composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ∀ a : ℕ, a < n → Nat.Coprime a n →
    (100 < n ∧ ¬ a.Prime ∧ ¬ (a + n).Prime ∧ ¬ (a + 2 * n).Prime) →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧
      (p : ℝ) < 3 * (n.totient : ℝ) * Real.log n * Real.log (n.totient : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2404_02329.main := by
  intro h1 h2 n hn a ha hcop
  by_cases h100 : n ≤ 100
  · exact h1 n hn a ha hcop (Or.inl h100)
  · by_cases hp0 : a.Prime
    · exact h1 n hn a ha hcop (Or.inr (Or.inl hp0))
    · by_cases hp1 : (a + n).Prime
      · exact h1 n hn a ha hcop (Or.inr (Or.inr (Or.inl hp1)))
      · by_cases hp2 : (a + 2 * n).Prime
        · exact h1 n hn a ha hcop (Or.inr (Or.inr (Or.inr hp2)))
        · exact h2 n hn a ha hcop ⟨Nat.lt_of_not_le h100, hp0, hp1, hp2⟩

end OMA.R_arxiv_2404_02329_R1
