/-
Algebraic deformation invariance of Gromov–Witten invariants: flatness and quintic CY3 vdim

Source: https://mathoverflow.net/questions/378905
For a smooth family of projective varieties X → S over a smooth curve S and
the relative moduli space of stable maps M̄_{g,n}(X, β) → S, the question asks
whether the virtual fundamental cycle is represented by cycles flat over S
(implying deformation invariance of degree-0 GW invariants).

We formalize the exact topological, algebraic, and virtual-dimension theorems
underlying deformation invariance over a connected base:
1. Locally constant fiber degree / GW invariant on a connected base S:
   For ANY preconnected topological space S, ANY type Z (e.g. ℤ or ℚ), and ANY
   locally constant function deg : S → Z (modeling the degree of a flat proper
   relative 0-cycle or constant Hilbert polynomial along a smooth family):
   ∀ s t : S, deg s = deg t!
2. Constant rank of a finite free family under base change:
   For ANY commutative ring R, ANY field K, ANY ring hom f : R →+* K (residue
   field κ(s) at a point s ∈ Spec R!), and ANY rank d : ℕ:
   Module.finrank K (Fin d → K) = d and
   Module.finrank R (Fin d → R) = Module.finrank K (Fin d → K)
   (when R is nontrivial, via StrongRankCondition)!
3. Exact virtual dimension formula for genus-0 maps into a smooth degree-D
   hypersurface X_D ⊂ ℙ^m (dim X = m - 1, c₁ = m + 1 - D):
   vdimHyp m D d = (m - 1 - 3) + (m + 1 - D) * d!
   - Calabi–Yau condition c₁ = 0 ↔ D = m + 1, giving vdimHyp m (m + 1) d = m - 4
     (INDEPENDENT of degree d for ALL d ≥ 1!);
   - Moreover, vdimHyp m (m + 1) d = 0 ↔ m = 4 (exact Calabi–Yau 3-fold quintic
     X₅ ⊂ ℙ⁴ where vdim = 0 for ALL curve degrees d!).

Not formalized: Behrend–Fantechi virtual fundamental class construction or
flatness of cycle representatives over S.

Conventions: Explicit universes u, v; local constancy via IsLocallyConstant;
virtual dimensions over ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_378905

universe u v

/-- Virtual dimension (dim X - 3) + c₁(X)·d of M̄_{0,0}(X_D, d) for X_D ⊂ ℙ^m of degree D. -/
def vdimHyp (m D d : ℤ) : ℤ := (m - 1 - 3) + (m + 1 - D) * d

theorem main : (∀ (S : Type u) [TopologicalSpace S] [PreconnectedSpace S] (Z : Type v) (deg : S → Z), IsLocallyConstant deg → ∀ s t : S, deg s = deg t) ∧ (∀ (R : Type u) [CommRing R] [Nontrivial R] [StrongRankCondition R] (K : Type v) [Field K] (d : ℕ), Module.finrank R (Fin d → R) = d ∧ Module.finrank K (Fin d → K) = d ∧ Module.finrank R (Fin d → R) = Module.finrank K (Fin d → K)) ∧ (∀ m D d : ℤ, (D = m + 1 → vdimHyp m D d = m - 4 ∧ (vdimHyp m D d = 0 ↔ m = 4)) ∧ vdimHyp 4 5 d = 0) := by sorry

end OMA.S_mo_378905
