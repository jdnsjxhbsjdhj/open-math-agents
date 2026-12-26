import Mathlib

/-!
# The morphism det / nu from GU(2,1) to the CM torus, via the top exterior power

Source: https://mathoverflow.net/questions/372916

The post considers theta : GU(2,1) to T = Res_{E/Q} G_m, g to det(g) / nu(g), and asks what the
induced map of Shimura varieties does on moduli: how to make a CM elliptic curve out of a PEL
abelian 3-fold A, functorially, ideally with h^1 equal to the twist (wedge^3_E h^1(A))(-1).

The theorem main proves the linear algebra behind that recipe, after base change along an
embedding E into C (signature (2,1) form J = diag(1, 1, -1)):
1. over every commutative ring R (for instance O_E, E or C, so compatibly with base change), the
   top exterior power of R^3 is free of rank one and every endomorphism g acts on it by det g:
   wedge^3 h^1(A) is a rank one module on which GU acts through det;
2. the similitudes of J form a monoid with multiplicative multiplier nu, and
   theta(g) = det(g) / nu(g) is multiplicative;
3. theta(g) is a similitude of the rank one hermitian space with the same multiplier as g:
   conj(theta g) theta g = nu(g), so the polarization of A induces one on the twisted line
   (the Tate twist (-1) divides the action by nu);
4. for the Hodge cocharacter h(z) = diag(z, z, conj z), theta(h(z)) = z, the Shimura datum of T,
   and theta(g h(z) g^-1) = z for every similitude g: theta is constant on the hermitian
   symmetric domain, so the morphism Sh_G to Sh_T is locally constant;
5. among diagonal Hodge cocharacters with k entries z and 3 - k entries conj z, the twisted top
   exterior power has the Hodge type of h^1 of a CM elliptic curve of the same type
   (det / (z conj z) equal to z for all z) exactly for k = 2, the signature of the post.
-/

namespace OMA.S_mo_372916

/-- The hermitian form of signature (2,1). -/
def J : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -1]

/-- A is a unitary similitude of J with real multiplier nu. -/
def IsSimil (A : Matrix (Fin 3) (Fin 3) ℂ) (nu : ℝ) : Prop :=
  A.conjTranspose * J * A = (nu : ℂ) • J ∧ nu ≠ 0

/-- The morphism theta = det / nu. -/
noncomputable def theta (A : Matrix (Fin 3) (Fin 3) ℂ) (nu : ℝ) : ℂ := A.det / (nu : ℂ)

/-- The Hodge cocharacter z to diag(z, z, conj z) of the Shimura datum of GU(2,1). -/
def hodge (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![z, z, star z]

theorem main :
    (∀ (R : Type) [CommRing R] (g : Module.End R (Fin 3 → R)) (x : ⋀[R]^3 (Fin 3 → R)),
      exteriorPower.map 3 g x = LinearMap.det g • x) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R], Module.finrank R (⋀[R]^3 (Fin 3 → R)) = 1) ∧
    (∀ (A B : Matrix (Fin 3) (Fin 3) ℂ) (nu mu : ℝ), IsSimil A nu → IsSimil B mu →
      IsSimil (A * B) (nu * mu) ∧ theta (A * B) (nu * mu) = theta A nu * theta B mu) ∧
    (∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (nu : ℝ), IsSimil A nu →
      star (theta A nu) * theta A nu = (nu : ℂ)) ∧
    (∀ z : ℂ, z ≠ 0 → IsSimil (hodge z) (Complex.normSq z) ∧
      theta (hodge z) (Complex.normSq z) = z) ∧
    (∀ (g : Matrix (Fin 3) (Fin 3) ℂ) (mu : ℝ), IsSimil g mu → ∀ z : ℂ, z ≠ 0 →
      IsSimil (g * hodge z * g⁻¹) (Complex.normSq z) ∧
      theta (g * hodge z * g⁻¹) (Complex.normSq z) = z) ∧
    (∀ k : ℕ, k ≤ 3 →
      ((∀ z : ℂ, z ≠ 0 → z ^ k * star z ^ (3 - k) / (z * star z) = z) ↔ k = 2)) := by
  sorry

end OMA.S_mo_372916
