import OMAReductions.R_arxiv_1908_04125_R1

namespace OMA.R_arxiv_1908_04125_R1_H2_R1

/-- By the nontriviality of the center of a finite `p`-group, every finite simple group of
    non-prime order is neither trivial nor a prime power, hence has at least two distinct prime
    divisors. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → ¬ (Nat.card G).Prime →
    2 ≤ (Nat.card G).primeFactors.card

/-- Minimal logarithmic signatures for non-prime-power finite simple groups without exact
    proper subgroup factorizations. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → ¬ (Nat.card G).Prime →
    2 ≤ (Nat.card G).primeFactors.card →
    (∀ A B : Subgroup G, A ≠ ⊤ → B ≠ ⊤ → A ⊓ B = ⊥ → Nat.card A * Nat.card B ≠ Nat.card G) →
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

theorem main : H1 → H2 → OMA.R_arxiv_1908_04125_R1.H2 := by
  intro h1 h2 G _ _ hsimple hnprime hnofac
  exact h2 G hsimple hnprime (h1 G hsimple hnprime) hnofac

end OMA.R_arxiv_1908_04125_R1_H2_R1
