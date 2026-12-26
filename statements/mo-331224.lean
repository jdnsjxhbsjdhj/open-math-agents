/-
Čech-to-cohomology 5-term exact sequence, E₂ degeneration, and finite-flat norm kill on G_m

Source: https://mathoverflow.net/questions/331224
For a finite morphism f : X → Y between smooth varieties of the same dimension
over an algebraically closed field (flat by miracle flatness, hence an fppf
covering), the question asks when the Čech-to-cohomology spectral sequence for
fppf cohomology of G_m degenerates at the E₂ page, noting interest in Picard
group relations on smooth projective curves.

We formalize the exact homological-algebra and Galois/norm theorems underlying
the low-degree sequence and E₂ degeneration criterion:
1. Low-degree 5-term exact sequence of a first-quadrant cohomology spectral
   sequence E₂^{p,q} ⇒ H^{p+q}:
   Given a k-linear differential d₂ : E01 →ₗ[k] E20, a short exact sequence
   0 → E10 --i1--> H1 --p1--> ker(d₂) → 0, and an injection
   i2 : (E20 / im d₂) →ₗ[k] H2:
   - Exactness at H1: im(i1) = ker(ι ∘ p1) where ι : ker(d₂) ↪ E01;
   - Exactness at E01: im(ι ∘ p1) = ker(d₂);
   - Exactness at E20: im(d₂) = ker(i2 ∘ mkQ);
   - Exact rank conservation (finite-dim):
     finrank H1 = finrank E10 + finrank (ker d₂), and
     finrank (E20 / im d₂) ≤ finrank H2;
   - E₂ degeneration criterion: d₂ = 0 ↔ Function.Surjective (ι ∘ p1), and
     whenever d₂ = 0, finrank H1 = finrank E10 + finrank E01 and
     finrank E20 ≤ finrank H2!
2. Finite-flat norm-restriction identity for G_m on degree-d covers:
   For ANY finite-dimensional field extension L / K of degree d = finrank K L
   (e.g. function fields of a finite flat cover f : X → Y of smooth curves!):
   - Algebra.norm K (algebraMap K L x) = x ^ d for ALL x : K;
   - On multiplicative units G_m(K) = Kˣ, norm(ι(u)) = u ^ d, so every element
     in ker(ι) is trivial, and every element u : Kˣ with norm(ι(u)) = 1
     satisfies u ^ d = 1 (d-torsion in G_m!).

Not formalized: constructing the fppf Čech-to-derived spectral sequence on
schemes or deciding when d₂^{0,1} vanishes for non-Galois finite curve covers.

Conventions: Explicit universes u, v; linear maps via LinearMap; field norm
via Algebra.norm.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_331224

universe u v

theorem main : (∀ (k : Type u) [Field k] (E10 E01 E20 H1 H2 : Type v) [AddCommGroup E10] [Module k E10] [AddCommGroup E01] [Module k E01] [AddCommGroup E20] [Module k E20] [AddCommGroup H1] [Module k H1] [AddCommGroup H2] [Module k H2] [FiniteDimensional k E10] [FiniteDimensional k E01] [FiniteDimensional k E20] [FiniteDimensional k H1] [FiniteDimensional k H2] (d2 : E01 →ₗ[k] E20) (i1 : E10 →ₗ[k] H1) (p1 : H1 →ₗ[k] LinearMap.ker d2) (i2 : (E20 ⧸ LinearMap.range d2) →ₗ[k] H2), Function.Injective i1 → Function.Surjective p1 → LinearMap.range i1 = LinearMap.ker p1 → Function.Injective i2 → let edge1 : H1 →ₗ[k] E01 := (LinearMap.ker d2).subtype.comp p1; let edge2 : E20 →ₗ[k] H2 := i2.comp (Submodule.mkQ (LinearMap.range d2)); LinearMap.range i1 = LinearMap.ker edge1 ∧ LinearMap.range edge1 = LinearMap.ker d2 ∧ LinearMap.range d2 = LinearMap.ker edge2 ∧ Module.finrank k H1 = Module.finrank k E10 + Module.finrank k (LinearMap.ker d2) ∧ Module.finrank k (E20 ⧸ LinearMap.range d2) ≤ Module.finrank k H2 ∧ (d2 = 0 ↔ Function.Surjective edge1) ∧ (d2 = 0 → Module.finrank k H1 = Module.finrank k E10 + Module.finrank k E01 ∧ Module.finrank k E20 ≤ Module.finrank k H2)) ∧ (∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L], (∀ x : K, Algebra.norm K (algebraMap K L x) = x ^ Module.finrank K L) ∧ (∀ u : Kˣ, Algebra.norm K (algebraMap K L u.val) = 1 → u ^ Module.finrank K L = 1)) := by sorry

end OMA.S_mo_331224
