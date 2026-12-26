import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Do there exist imitation BG's?

Source: https://mathoverflow.net/questions/432889

Let `G` be a finite group. Call a connected finite CW-complex `X` an *imitation `BG`*
relative to a prime `p` if `π₁(X) ≅ G` and `π_k(X)` is `p`-adically trivial for all `k > 1`.
This asks whether there exist nontrivial imitation `BG`'s (i.e. with `G` nontrivial).
-/

namespace OMA.S_mo_432889

open Topology

universe u v

/-- A connected finite CW-complex `X` is an imitation `BG` relative to a prime `p` if
`π₁(X) ≅ G` and the `p`-adic completion of `π_k(X)` is trivial for every `k > 1`. -/
def IsImitationBG (G : Type u) [Group G] (p : ℕ)
    (X : Type v) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] : Prop :=
  ConnectedSpace X ∧
  RelCWComplex.Finite (Set.univ : Set X) ∧
  ∃ x : X, Nonempty (FundamentalGroup X x ≃* G) ∧
    ∀ k : ℕ, Subsingleton
      (AdicCompletion (Ideal.span {(p : ℤ)}) (Additive (HomotopyGroup.Pi (k + 2) X x)))

/-- Do there exist nontrivial imitation `BG`'s? -/
theorem main :
    ∃ (G : Type u) (_ : Group G), Finite G ∧ Nontrivial G ∧
      ∃ p : ℕ, p.Prime ∧
        ∃ (X : Type v) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : CWComplex (Set.univ : Set X)),
          IsImitationBG G p X := by
  sorry

end OMA.S_mo_432889
