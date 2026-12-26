import Mathlib

/-!
# The spheres operad: homotopy classes of operations in the circle colour

Source: https://mathoverflow.net/questions/142093

The coloured operad of the question contains, for the colour S^1, the operations
(S^1)^ι to S^1 for every finite set ι of inputs, with composition f o (g_i)_i whose inputs
are indexed by the disjoint union of the input sets of the g_i. Main computes this circle
coloured suboperad at the level of components, together with its composition: there is a
degree vector in Z^ι for each operation which is a complete homotopy invariant, every vector
is realised by the monomial z to prod_i z_i^(d_i), and composition becomes
deg(f o (g_i)) (i, k) = deg(f)(i) * deg(g_i)(k). So pi_0 of the circle part of the operad is the
operad of integer vectors with this composition law, determined by pi_1(S^1) = Z. The circle
is modelled by Mathlib Circle, the unit sphere of the complex plane.
-/

namespace OMA.S_mo_142093

/-- The monomial operation z to prod_i z_i^(d_i) from the torus (S^1)^ι to S^1. -/
noncomputable def mono {ι : Type} [Fintype ι] (d : ι → ℤ) : C(ι → Circle, Circle) :=
  ⟨fun z => ∏ i, z i ^ d i,
    continuous_finsetProd _ (fun i _ => (continuous_zpow (d i)).comp (continuous_apply i))⟩

/-- Operadic composition f o (g_i)_i; the inputs of the composite are indexed by Σ i, κ i. -/
noncomputable def ocomp {ι : Type} {κ : ι → Type} (f : C(ι → Circle, Circle))
    (g : (i : ι) → C(κ i → Circle, Circle)) : C((Σ i, κ i) → Circle, Circle) :=
  f.comp ⟨fun z i => g i (fun k => z ⟨i, k⟩),
    continuous_pi fun i => (g i).continuous.comp (continuous_pi fun k => continuous_apply _)⟩

theorem main : ∃ deg : (ι : Type) → [Fintype ι] → C(ι → Circle, Circle) → (ι → ℤ),
    (∀ (ι : Type) [Fintype ι] (f g : C(ι → Circle, Circle)),
      f.Homotopic g ↔ deg ι f = deg ι g) ∧
    (∀ (ι : Type) [Fintype ι] (d : ι → ℤ), deg ι (mono d) = d) ∧
    (∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (f : C(ι → Circle, Circle))
      (g : (i : ι) → C(κ i → Circle, Circle)),
      deg (Σ i, κ i) (ocomp f g) = fun p => deg ι f p.1 * deg (κ p.1) (g p.1) p.2) := by
  sorry

end OMA.S_mo_142093
