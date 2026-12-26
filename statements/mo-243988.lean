import Mathlib

/-!
Source: https://mathoverflow.net/questions/243988
Credit: @Kay0k1

Comparison of Garding hyperbolicity and strict hyperbolicity for homogeneous
principal symbol determinants on ℝ^4:
1. The elliptic symbol P_ell(x) = x_0^2 + x_1^2 + x_2^2 + x_3^2 is NOT
   Garding hyperbolic with respect to any vector θ ∈ ℝ^4.
2. The weakly hyperbolic (Leray-Ohya type) symbol P_weak(x) = (x_0^2 - x_1^2)^2
   IS Garding hyperbolic with respect to e_0, yet has NO simple real roots
   (its t-derivative vanishes at every root for ξ = e_1).
3. The strictly hyperbolic wave symbol P_strict(x) = x_0^2 - x_1^2 IS
   Garding hyperbolic with respect to e_0 and admits two distinct simple real
   roots (±1) along ξ = e_1.
Scope: explicit algebraic separation of elliptic, weakly hyperbolic, and
strictly hyperbolic principal symbol determinants in ℝ^4, not the full
Gevrey-class Cauchy problem theorem of Leray-Ohya.
-/

namespace OMA.S_mo_243988

def isGardingHyperbolic (P : (Fin 4 → ℂ) → ℂ) (θ : Fin 4 → ℝ) : Prop :=
  P (fun i => (θ i : ℂ)) ≠ 0 ∧
  ∀ (ξ : Fin 4 → ℝ) (t : ℂ), P (fun i => (ξ i : ℂ) + t * (θ i : ℂ)) = 0 → t.im = 0

def P_ell (x : Fin 4 → ℂ) : ℂ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

def P_weak (x : Fin 4 → ℂ) : ℂ :=
  (x 0 ^ 2 - x 1 ^ 2) ^ 2

def P_strict (x : Fin 4 → ℂ) : ℂ :=
  x 0 ^ 2 - x 1 ^ 2

def e0 : Fin 4 → ℝ := Pi.single 0 1
def e1 : Fin 4 → ℝ := Pi.single 1 1

theorem main :
  (∀ θ : Fin 4 → ℝ, ¬ isGardingHyperbolic P_ell θ) ∧
  isGardingHyperbolic P_weak e0 ∧
  (∀ t : ℂ, P_weak (fun i => (e1 i : ℂ) + t * (e0 i : ℂ)) = 0 →
    deriv (fun s : ℂ => P_weak (fun i => (e1 i : ℂ) + s * (e0 i : ℂ))) t = 0) ∧
  isGardingHyperbolic P_strict e0 ∧
  (∃ t₁ t₂ : ℝ, t₁ ≠ t₂ ∧
    P_strict (fun i => (e1 i : ℂ) + (t₁ : ℂ) * (e0 i : ℂ)) = 0 ∧
    P_strict (fun i => (e1 i : ℂ) + (t₂ : ℂ) * (e0 i : ℂ)) = 0 ∧
    deriv (fun s : ℂ => P_strict (fun i => (e1 i : ℂ) + s * (e0 i : ℂ))) (t₁ : ℂ) ≠ 0 ∧
    deriv (fun s : ℂ => P_strict (fun i => (e1 i : ℂ) + s * (e0 i : ℂ))) (t₂ : ℂ) ≠ 0) := by
  sorry

end OMA.S_mo_243988
