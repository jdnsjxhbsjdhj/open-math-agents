import Mathlib

/-!
# Finite dimensional approximation and non-compact moduli spaces

Source: https://mathoverflow.net/questions/287437
Credit: @Kay0k1

The post asks what prevents finite dimensional approximations, as in the work of Bauer and Furuta on
the Seiberg-Witten equations, for Donaldson theory, and how much the missing compactness of the moduli
spaces matters.

The theorem isolates the part of the method that uses compactness.  The setting is the one of Bauer
and Furuta: a map `f = L + c` between Hilbert spaces, `L` linear with finite dimensional kernel and
closed range (for example Fredholm), and `c` continuous and compact, that is bounded sets have
relatively compact images.  The zero set of `f` is the moduli space, before the quotient by the
constant gauge transformations.  For a finite dimensional `W ⊆ F` with orthogonal projection `P_W`, the
approximation of `f` is `L + P_W c`; it maps `L⁻¹(W)` to `W`.

(1) On each closed ball `f` is proper.
(2) The zero set of `f` is compact if and only if it is bounded.
(3) Let `S` be closed and bounded without zeros of `f`.  Then there is a finite dimensional `W₀` such
    that the approximations for all `W, W' ⊇ W₀`, and all maps on the segment between two of them, have
    no zeros in `S`.  If all zeros of `f` lie in the open ball of radius `r`, one can take the sphere of
    radius `r` for `S`: so the approximations have a well defined stable homotopy class.
(4) If the zero set of `f` is not compact, then `f` has zeros of arbitrarily large norm.  So no sphere
    bounds all zeros, and `f` does not tend to infinity at infinity, that is `f` has no continuous
    extension to the one point compactifications.

For Donaldson theory: in every Sobolev setting in which the anti-self-dual equation with gauge fixing
has the form `L + c`, bounded parts of the moduli space cause no problem by (1) and (3).  A sequence of
instantons that bubbles has no convergent subsequence, so by (1) its norm is unbounded, and by (4) the
construction of Bauer and Furuta fails.  This is the obstacle; for the Seiberg-Witten equations the a
priori bound excludes it.

Caveats: the application is an interpretation.  The anti-self-dual equation, its Sobolev setting and the
bubbling of instantons are not formalized.  The action of the gauge group and reducible connections,
which are a second obstacle, are not treated.  The theorem does not exclude other constructions, for
example ones which use the Uhlenbeck compactification.
-/

namespace OMA.S_mo_287437

open Metric Bornology

theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      (L : E →L[ℝ] F) (c : E → F),
      FiniteDimensional ℝ (LinearMap.ker (L : E →ₗ[ℝ] F)) → IsClosed (Set.range L) →
      Continuous c → (∀ r, IsCompact (closure (c '' closedBall 0 r))) →
      -- (1)
      (∀ r K, IsCompact K → IsCompact (closedBall 0 r ∩ {x | L x + c x ∈ K})) ∧
      -- (2)
      (IsCompact {x | L x + c x = 0} ↔ IsBounded {x | L x + c x = 0}) ∧
      -- (3)
      (∀ S : Set E, IsClosed S → IsBounded S → (∀ x ∈ S, L x + c x ≠ 0) →
        ∃ W₀ : Submodule ℝ F, FiniteDimensional ℝ W₀ ∧
          ∀ (W W' : Submodule ℝ F) [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'],
            W₀ ≤ W → W₀ ≤ W' → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ S,
              L x + ((1 - t) • W.starProjection (c x) + t • W'.starProjection (c x)) ≠ 0) ∧
      -- (4)
      (¬ IsCompact {x | L x + c x = 0} →
        (∀ r : ℝ, ∃ x, L x + c x = 0 ∧ r < ‖x‖) ∧
          ¬ Filter.Tendsto (fun x => L x + c x) (cobounded E) (cobounded F)) := by
  sorry

end OMA.S_mo_287437
