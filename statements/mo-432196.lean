import Mathlib

/-!
Source: https://mathoverflow.net/questions/432196
Credit: @Kay0k1

Pointed case C = Vec_G, G a finite group, worked out on the actual objects.
Here Z(C) = Rep D(G), and the Frobenius algebra R(1) is the function algebra
Fun(G) = (G -> C) with pointwise product, sitting in Rep(G) inside Z(C) with G acting
by left translation. The subfactor built from the Q-system R(1) has
N' ∩ M = Hom(1, R(1)) and N' ∩ M_1 = End(R(1)).
Proved here:
1. Hom(1, R(1)) is one dimensional: the translation invariant functions are exactly
   the constants (R(1) is haploid, so the subfactor is irreducible).
2. The product of R(1) is G-equivariant, and the counit (sum over G) is invariant and
   gives a nondegenerate pairing (R(1) is a Frobenius algebra in Rep G).
3. End(R(1)), the G-equivariant endomorphisms of Fun(G), is isomorphic as an algebra to
   the group algebra C[G], via an explicit injective algebra map Phi with
   Phi(a)(f)(x) = sum over y of a(y) f(x y), whose range is exactly the commutant.
Since C[G] has dimension |G| = dim R(1) = index, the R(1) subfactor is an irreducible
depth 2 subfactor whose 2-box algebra is the Kac algebra C[G], the dual of the weak Hopf
algebra H = Fun(G) with Rep(H) = Vec_G. So in the pointed case the R(1) subfactor is the
dual of the Nikshych-Vainerman subfactor of H. General unitary fusion categories are
not treated.
-/

namespace OMA.S_mo_432196

/-- Left translation action of G on Fun(G). -/
noncomputable def leftReg (G : Type) [Group G] (g : G) : Module.End ℂ (G → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun x : G => g⁻¹ * x)

theorem main :
  ∀ (G : Type) [Group G] [Fintype G],
    (∀ f : G → ℂ, (∀ g : G, leftReg G g f = f) ↔ ∃ c : ℂ, f = fun _ => c) ∧
    (∀ (g : G) (f h : G → ℂ), leftReg G g (f * h) = leftReg G g f * leftReg G g h) ∧
    (∀ (g : G) (f : G → ℂ), ∑ x, leftReg G g f x = ∑ x, f x) ∧
    (∀ f : G → ℂ, (∀ h : G → ℂ, ∑ x, f x * h x = 0) → f = 0) ∧
    ∃ Φ : MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ (G → ℂ),
      Function.Injective Φ ∧
      (∀ (a : MonoidAlgebra ℂ G) (f : G → ℂ) (x : G), Φ a f x = ∑ y, a.coeff y * f (x * y)) ∧
      (∀ T : Module.End ℂ (G → ℂ),
        (∀ g : G, T * leftReg G g = leftReg G g * T) ↔ T ∈ Set.range Φ) := by
  sorry

end OMA.S_mo_432196
