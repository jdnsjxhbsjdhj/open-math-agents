import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
Source: https://mathoverflow.net/questions/67165
Credit: @Kay0k1

Discrete loop group models (in particular the group model for loops
on a classifying space of a discrete group). In positive degree every
singular simplex is degenerate: any additive quotient killing constant
simplices vanishes. In degree zero the Pontryagin ring of chains is the
monoid algebra on singular points, identified here with the ring A
specified by the additive coproduct property and multiplication of the
summand units. These are the degree-zero data of the wedge of copies
of HZ indexed by G with the multiplication induced by G.

We prove the comparison is multiplicative, not just additive, by
constructing the inverse on generators. The coproduct data are hypotheses;
we do not construct spectra, prove the stable correspondence, or treat
non-discrete loop models with higher homology.
-/

namespace OMA.S_mo_67165

abbrev Delta (n : ℕ) := ↥(stdSimplex ℝ (Fin (n + 1)))

open MonoidAlgebra

theorem main :
    ∀ (G : Type) [Monoid G] [TopologicalSpace G] [DiscreteTopology G] [ContinuousMul G],
      (∀ (n : ℕ) (B : Type) [AddCommGroup B]
        (q : MonoidAlgebra ℤ C(Delta (n+1), G) →+ B),
        (∀ g : G, q (single (ContinuousMap.const _ g) 1) = 0) → q = 0) ∧
      ∀ (A : Type) [Ring A] (j : G →* A),
        (∀ (B : Type) [AddCommGroup B] (f : G → B), ∃! u : A →+ B, ∀ g, u (j g) = f g) →
        ∃ e : MonoidAlgebra ℤ C(Delta 0, G) ≃+* A,
          ∀ g : G, e (single (ContinuousMap.const _ g) 1) = j g := by
  sorry

end OMA.S_mo_67165
