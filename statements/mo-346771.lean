import Mathlib

/-!
# Relative closedness of the polar set in the proof of Kashiwara-Schapira 4.3.2 (ii)

Source: https://mathoverflow.net/questions/346771

The post tries to prove part (ii) of Theorem 4.3.2 of Sheaves on Manifolds from the formula
RGamma(V, mu_M F) = RGamma_{V^o}(T_M X, nu_M F), for V an open convex cone in the conormal bundle.
Here V^o is the set of all y in T_M X with pi(y) in tau(V) and <y, x> nonnegative for every x in V over
pi(y).  The author is stuck because V^o has no reason to be closed, and remarks in a comment that
the argument would go through if V^o were closed in the part of T_M X lying over tau(V).

This is settled here for an arbitrary real vector bundle E over a topological space M
(E plays the role of T_M X) and an arbitrary open subset V of the dual bundle.
(1) tau(V) is open, and V^o is always relatively closed in the open set pi^{-1}(tau(V)).
(2) V^o is closed in the whole total space exactly when tau(V) is closed in M.
(3) If M is connected this happens exactly when V is empty or V meets every fibre.
(4) So global closedness does fail: there is a nonempty open V in the dual of the trivial line
    bundle over the real line, with convex conic fibres, for which V^o is not closed.

Caveats: this is the missing topological step about V^o which the post isolates.  The derived
category statement 4.3.2 (ii), the specialization functor and the Fourier-Sato transform are
not formalized.  Neither convexity nor conicity of V is needed for (1), (2), (3).
-/

namespace OMA.S_mo_346771

open Bundle

/-- The total space of the dual bundle of `E`. -/
abbrev DualTot {M : Type} [TopologicalSpace M] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] : Type :=
  TotalSpace (F →L[ℝ] ℝ) (fun x => E x →L[ℝ] Bundle.Trivial M ℝ x)

/-- The polar set `V^o` of the post. -/
def polar {M : Type} [TopologicalSpace M] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (V : Set (DualTot F E)) : Set (TotalSpace F E) :=
  {y | (∃ x ∈ V, x.proj = y.proj) ∧
    ∀ ξ : E y.proj →L[ℝ] Bundle.Trivial M ℝ y.proj, (⟨y.proj, ξ⟩ : DualTot F E) ∈ V →
      (0 : ℝ) ≤ ξ y.snd}

theorem main :
    (∀ (M : Type) [TopologicalSpace M] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
      [VectorBundle ℝ F E]
      (V : Set (DualTot F E)), IsOpen V →
        IsOpen (TotalSpace.proj '' V) ∧
        (∃ C : Set (TotalSpace F E), IsClosed C ∧
          polar F E V = C ∩ TotalSpace.proj ⁻¹' (TotalSpace.proj '' V)) ∧
        (IsClosed (polar F E V) ↔ IsClosed (TotalSpace.proj '' V)) ∧
        (ConnectedSpace M →
          (IsClosed (polar F E V) ↔ V = ∅ ∨ TotalSpace.proj '' V = Set.univ))) ∧
    (∃ V : Set (DualTot ℝ (Bundle.Trivial ℝ ℝ)), IsOpen V ∧ V.Nonempty ∧
      (∀ m : ℝ, Convex ℝ {ξ : ℝ →L[ℝ] ℝ | (⟨m, ξ⟩ : DualTot ℝ (Bundle.Trivial ℝ ℝ)) ∈ V} ∧
        ∀ ξ : ℝ →L[ℝ] ℝ, ∀ c : ℝ, 0 < c → (⟨m, ξ⟩ : DualTot ℝ (Bundle.Trivial ℝ ℝ)) ∈ V →
          (⟨m, c • ξ⟩ : DualTot ℝ (Bundle.Trivial ℝ ℝ)) ∈ V) ∧
      ¬ IsClosed (polar ℝ (Bundle.Trivial ℝ ℝ) V)) := by
  sorry

end OMA.S_mo_346771
