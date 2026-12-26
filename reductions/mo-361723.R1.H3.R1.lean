import OMAReductions.R_mo_361723_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction R1 for mo-361723.R1.H3 (contractibility of simply connected acyclic finite clique realizations).

Splits H3 into two classical algebraic topology theorems:
- H1: Single-degree Hurewicz vanishing theorem (n >= 2) for arbitrary topological spaces:
  if X is path-connected with trivial homotopy groups below degree n and vanishing n-th integral
  singular homology, then its n-th homotopy group is trivial.
- H2: Whitehead contractibility theorem for finite clique realizations:
  a path-connected finite clique realization with trivial homotopy groups in all positive degrees
  is contractible.

The proof of main deduces triviality of pi_1 from SimplyConnectedSpace via pi1EquivFundamentalGroup,
applies H1 by strong induction on n to kill all positive homotopy groups, and concludes via H2.
-/

open CategoryTheory Limits AlgebraicTopology OMA.S_mo_361723

namespace OMA.R_mo_361723_R1_H3_R1

/-- H1: Single-degree Hurewicz vanishing theorem for arbitrary topological spaces (n >= 2). -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x₀ : X) (n : ℕ),
    2 ≤ n →
    PathConnectedSpace X →
    (∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (HomotopyGroup.Pi k X x₀)) →
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) →
    Subsingleton (HomotopyGroup.Pi n X x₀)

/-- H2: Whitehead contractibility theorem for finite clique realizations. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
    PathConnectedSpace ↥(cliqueRealization H) →
    (∀ n : ℕ, 1 ≤ n → ∀ x : ↥(cliqueRealization H),
      Subsingleton (HomotopyGroup.Pi n ↥(cliqueRealization H) x)) →
    ContractibleSpace ↥(cliqueRealization H)

theorem main : H1 → H2 → OMA.R_mo_361723_R1.H3 := by
  intro h1 h2 W _ H hsc hacyc
  have hpc : PathConnectedSpace ↥(cliqueRealization H) := inferInstance
  have hpi : ∀ n : ℕ, 1 ≤ n → ∀ x : ↥(cliqueRealization H),
      Subsingleton (HomotopyGroup.Pi n ↥(cliqueRealization H) x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn x
      by_cases hn1 : n = 1
      · subst hn1
        exact (HomotopyGroup.pi1EquivFundamentalGroup
          (X := ↥(cliqueRealization H)) (x := x)).injective.subsingleton
      · have hn2 : 2 ≤ n := by omega
        have hlt : ∀ k : ℕ, 1 ≤ k → k < n →
            Subsingleton (HomotopyGroup.Pi k ↥(cliqueRealization H) x) :=
          fun k hk1 hkn => ih k hkn hk1 x
        exact h1 ↥(cliqueRealization H) x n hn2 hpc hlt (hacyc n (by omega))
  exact h2 H hpc hpi

end OMA.R_mo_361723_R1_H3_R1
