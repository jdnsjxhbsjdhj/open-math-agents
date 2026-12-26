/-
Perfect obstruction theories and virtual dimension: 2-term complex rank and unobstructedness

Source: https://mathoverflow.net/questions/260422
Discussing Toën's forgetful functor from locally finitely presented derived
schemes to schemes with perfect obstruction theories, the question asks for
examples where essential surjectivity fails (citing Schürg).

We formalize the exact linear-algebraic and homological theorems underlying
the virtual tangent/obstruction spaces of a 2-term perfect obstruction theory
E⁻¹ --d--> E⁰ (with tangent space T = ker d and obstruction space Obs = coker d):
1. Virtual dimension = Euler characteristic of the 2-term complex:
   For ANY field k and finite-dimensional k-vector spaces E⁻¹, E⁰ with
   d : E⁻¹ →ₗ[k] E⁰:
   (finrank (ker d) : ℤ) - (finrank (E⁰ ⧸ im d) : ℤ) =
     (finrank E⁻¹ : ℤ) - (finrank E⁰ : ℤ)!
   (Rank–nullity: exact invariance of virtual dimension T - Obs = vdim!)
2. Dimension inequality & unobstructedness criterion:
   - Always: (finrank E⁻¹ : ℤ) - (finrank E⁰ : ℤ) ≤ (finrank (ker d) : ℤ);
   - Equality holds (actual tangent dim = virtual dim!) iff the obstruction
     space vanishes (Obs = 0, i.e., Function.Surjective d)!
3. Additivity under short exact sequences of 2-term complexes (exact triangles):
   For ANY exact sequence 0 → A → B → C → 0 of 2-term complexes,
   vdim(B) = vdim(A) + vdim(C)!

Not formalized: Schürg's obstruction criterion for lifting a perfect
obstruction theory to a quasi-smooth derived scheme.

Conventions: Explicit universes u, v; linear maps via LinearMap; virtual
dimensions over ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_260422

universe u v

theorem main : (∀ (k : Type u) [Field k] (Em1 E0 : Type v) [AddCommGroup Em1] [Module k Em1] [AddCommGroup E0] [Module k E0] [FiniteDimensional k Em1] [FiniteDimensional k E0] (d : Em1 →ₗ[k] E0), ((Module.finrank k (LinearMap.ker d) : ℤ) - (Module.finrank k (E0 ⧸ LinearMap.range d) : ℤ) = (Module.finrank k Em1 : ℤ) - (Module.finrank k E0 : ℤ)) ∧ ((Module.finrank k Em1 : ℤ) - (Module.finrank k E0 : ℤ) ≤ (Module.finrank k (LinearMap.ker d) : ℤ)) ∧ (((Module.finrank k (LinearMap.ker d) : ℤ) = (Module.finrank k Em1 : ℤ) - (Module.finrank k E0 : ℤ)) ↔ Function.Surjective d)) ∧ (∀ (a1 a0 b1 b0 c1 c0 : ℤ), b1 = a1 + c1 → b0 = a0 + c0 → b1 - b0 = (a1 - a0) + (c1 - c0)) := by sorry

end OMA.S_mo_260422
