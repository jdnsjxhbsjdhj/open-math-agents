/-
Li-Tian virtual fundamental class: locally free kernel W_2 and 5-canonical ampleness

Source: https://mathoverflow.net/questions/129778
In Li and Tian's construction of the virtual fundamental class for stable
maps (π : X -> S with marked points D), the question presents the exact
sequence
  0 -> W_2 -> W_1 -> f^* Ω_X -> 0
with W_1 = π^* π_*(ω_{X/S}(D)^{⊗ 5} ⊗ f^*(L ⊗ Ω_X)) ⊗ (ω_{X/S}(D)^{⊗ 5} ⊗ f^* L)^{-1},
and asks why W_2 is locally free and why the tensor power 5 is used.

We formalize the exact homological-algebra, splitting, and curve-degree
theorems answering both questions:
1. Why W_2 is locally free (exact sequence with projective/locally free W_1 and Q):
   For any commutative ring R and any exact sequence 0 -> W_2 -> W_1 --p--> Q -> 0
   (i.e. p surjective, W_2 = ker p) with W_1 and Q projective R-modules:
   - p admits an R-linear right inverse s : Q ->ₗ[R] W_1 (splitting the sequence!);
   - W_1 splits as a direct sum W_1 ≃ₗ[R] (ker p × Q);
   - ker p is a direct summand of a projective module, hence PROJECTIVE (locally
     free on fibers / Zariski-locally!);
   - Over a field k (finite-dimensional fibers), finrank (ker p) + finrank Q = finrank W_1.
2. Why tensor power m = 5 (positivity & very-ampleness margin on stable nodal curves!):
   For every stable n-pointed genus-g curve (2g - 2 + n >= 1, i.e., 3 <= 2g + n):
   - For m = 3: 3 * (2g - 2 + n) >= 2g + 1 (very ample degree threshold!),
     while for g = 1, n = 1, 3 * 1 = 3 < 5 = 2 * 1 + 3!
   - For m = 5: 5 * (2g - 2 + n) >= 2g + 3 for ALL (g, n) with 2g - 2 + n >= 1
     (giving a full margin of 2 beyond 2g + 1, ensuring vanishing of H^1 even
     after twisting down by two points for very ampleness!)!

Not formalized: cohomology and base change over an arbitrary scheme S or the
vanishing of Ext^2([W_1 -> Ω_{X/S}], O_X) on nodal curves.

Conventions: Explicit universes u, v; projectivity via Module.Projective;
splitting via LinearEquiv.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_129778

universe u v

/-- Stability inequality 2g - 2 + n ≥ 1 for a genus-g n-pointed nodal curve. -/
def IsStableCurve (g n : ℕ) : Prop := 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)

/-- Degree of the m-th log-canonical tensor power ω_C(D)^{⊗ m} on a genus-g n-pointed curve. -/
def logCanDeg (m g n : ℕ) : ℤ := (m : ℤ) * (2 * (g : ℤ) - 2 + (n : ℤ))

theorem main : (∀ (R : Type u) [CommRing R] (W₁ Q : Type v) [AddCommGroup W₁] [Module R W₁] [AddCommGroup Q] [Module R Q] [Module.Projective R W₁] [Module.Projective R Q] (p : W₁ →ₗ[R] Q), Function.Surjective p → (∃ s : Q →ₗ[R] W₁, p.comp s = LinearMap.id) ∧ Nonempty (W₁ ≃ₗ[R] (LinearMap.ker p × Q)) ∧ Module.Projective R (LinearMap.ker p)) ∧ (∀ (k : Type u) [Field k] (W₁ Q : Type v) [AddCommGroup W₁] [Module k W₁] [AddCommGroup Q] [Module k Q] [FiniteDimensional k W₁] (p : W₁ →ₗ[k] Q), Function.Surjective p → Module.finrank k (LinearMap.ker p) + Module.finrank k Q = Module.finrank k W₁) ∧ (∀ g n : ℕ, IsStableCurve g n → 2 * (g : ℤ) + 1 ≤ logCanDeg 3 g n ∧ 2 * (g : ℤ) + 3 ≤ logCanDeg 5 g n) ∧ (IsStableCurve 1 1 ∧ logCanDeg 3 1 1 < 2 * (1 : ℤ) + 3 ∧ logCanDeg 5 1 1 = 5 ∧ IsStableCurve 0 3 ∧ logCanDeg 5 0 3 = 5 ∧ IsStableCurve 2 0 ∧ logCanDeg 5 2 0 = 10) := by sorry

end OMA.S_mo_129778
