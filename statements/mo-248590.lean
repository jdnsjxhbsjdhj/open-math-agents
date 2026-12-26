/-
A_1 quotient singularity k[x, y]^{Z/2Z} ≅ k[u, v, w] / (u w - v^2)

Source: https://mathoverflow.net/questions/248590
The question notes Coh(C^2) = Mod(k[x, y]) and asks about the derived category
of Z/2Z-equivariant coherent sheaves on C^2 with the standard involution
(x, y) ↦ (-x, -y) (whose quotient C^2 / (Z/2Z) is the A_1 Kleinian surface
singularity, the spectrum of the invariant ring k[x, y]^{Z/2Z}).

We formalize the exact invariant-ring isomorphism and singularity criterion:
1. Standard Z/2Z sign involution σ : k[x, y] →ₐ[k] k[x, y], (x, y) ↦ (-x, -y):
   - σ is an involution (σ ∘ σ = id);
   - Over any field k with char k ≠ 2, a polynomial p ∈ k[x, y] is σ-invariant
     iff every monomial d ∈ p.support has even total degree (Even (d 0 + d 1)).
2. Exact invariant-subalgebra isomorphism k[u, v, w] / (u w - v^2) ≃ₐ[k] k[x, y]^{Z/2Z}:
   - Define a1Map : k[u, v, w] →ₐ[k] k[x, y] by u ↦ x^2, v ↦ x y, w ↦ y^2.
   - Its range is EXACTLY the invariant subalgebra k[x, y]^{Z/2Z} (every
     even-degree monomial x^a y^b is a product of x^2, x y, y^2!).
   - Its kernel is EXACTLY the principal ideal (u w - v^2)!
   - Hence k[u, v, w] / (u w - v^2) ≃ₐ[k] invSubalg k!
3. Singularity of the origin (0, 0, 0) on the A_1 quadric cone {u w - v^2 = 0}:
   F(0, 0, 0) = 0 and all three partial derivatives ∂_u F, ∂_v F, ∂_w F vanish
   at (0, 0, 0)!

Not formalized: Bridgeland-King-Reid's derived equivalence
D^b(Coh^{Z/2}(C^2)) ≃ D^b(Coh(Bl_0(C^2 / Z/2))).

Conventions: Explicit universe u; polynomial rings via MvPolynomial (Fin 2) k
and MvPolynomial (Fin 3) k; quotient via Ideal.Quotient.mkₐ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_248590

universe u

/-- Standard Z/2Z involution σ(x, y) = (-x, -y) on k[x, y]. -/
noncomputable def signInv (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval fun i => -MvPolynomial.X i

/-- Invariant subalgebra k[x, y]^{Z/2Z} = {p | σ(p) = p}. -/
noncomputable def invSubalg (k : Type u) [CommRing k] : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := {p | signInv k p = p}
  mul_mem' hp hq := by change signInv k (_ * _) = _; rw [map_mul, hp, hq]
  one_mem' := map_one (signInv k)
  add_mem' hp hq := by change signInv k (_ + _) = _; rw [map_add, hp, hq]
  zero_mem' := map_zero (signInv k)
  algebraMap_mem' c := (signInv k).commutes c

/-- Veronese / A_1 invariant homomorphism k[u, v, w] →ₐ[k] k[x, y]: (u, v, w) ↦ (x^2, xy, y^2). -/
noncomputable def a1Map (k : Type u) [CommRing k] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]

/-- Defining polynomial u * w - v^2 of the A_1 Kleinian surface singularity. -/
noncomputable def a1Poly (k : Type u) [CommRing k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

theorem main : (∀ (k : Type u) [CommRing k], (signInv k).comp (signInv k) = AlgHom.id k _) ∧ (∀ (k : Type u) [Field k], (2 : k) ≠ 0 → (∀ p : MvPolynomial (Fin 2) k, signInv k p = p ↔ ∀ d ∈ p.support, Even (d 0 + d 1)) ∧ (a1Map k).range = invSubalg k ∧ RingHom.ker (a1Map k).toRingHom = Ideal.span {a1Poly k} ∧ Nonempty ((MvPolynomial (Fin 3) k ⧸ Ideal.span {a1Poly k}) ≃ₐ[k] invSubalg k)) ∧ (∀ (k : Type u) [CommRing k], MvPolynomial.eval (fun _ : Fin 3 => (0 : k)) (a1Poly k) = 0 ∧ ∀ i : Fin 3, MvPolynomial.eval (fun _ : Fin 3 => (0 : k)) (MvPolynomial.pderiv i (a1Poly k)) = 0) := by sorry

end OMA.S_mo_248590
